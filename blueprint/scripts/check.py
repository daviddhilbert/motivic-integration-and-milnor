#!/usr/bin/env python3
"""Check or regenerate the blueprint of Motivic integration and Milnor fiber.

The check compares the registry with the numbered items of the paper, checks its dependency
graph, verifies the declaring files and lines and the three roots' transitive imports, and
checks the generated files, source revision and package inputs. With --rendered, also verify
the source links and dependency graph of the generated website.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import html
import json
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from urllib.parse import unquote, urlsplit

# The macOS system Python can redirect bytecode caches outside the checkout.
sys.dont_write_bytecode = True
import lean_anchors
from make_common import FIELDS, KINDS, PAPER, common_tex, strip_comments

ROOT = lean_anchors.ROOT
BP = ROOT / 'blueprint'
NODES = BP / 'nodes.json'
SECTIONS = BP / 'sections.json'
CONTENT = BP / 'src/content.tex'
LINKS = BP / 'src/source-links.tsv'
RECEIPT = BP / 'proof-source-manifest.json'
# The paper gives this lemma a number of its own, outside the sequence.
OWN_NUMBER = {'fib:disc': '3.27A'}
STATUSES = ('formalized', 'partial', 'assumed', 'not formalized')
PACKAGE_INPUTS = [
    f'section {n}/{file}'
    for n in lean_anchors.SECTIONS
    for file in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain', f'MilnorSection{n}.lean')
]
FINGERPRINTED = [PAPER, *PACKAGE_INPUTS, *(f'section {n}/README.md' for n in lean_anchors.SECTIONS)]
LEAN_SOURCES = [*PACKAGE_INPUTS, *(f':(glob)section {n}/**/*.lean' for n in lean_anchors.SECTIONS)]
PAPER_KINDS = dict(zip(
    ('defn', 'lem', 'prop', 'thm', 'cor', 'rem', 'nota', 'exam'), KINDS
))


def load(path):
    return json.loads(path.read_text(encoding='utf-8'))


def dump(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')


def paper_inventory():
    """Return section headings and the (printed number, label) for each numbered item."""
    paper = strip_comments((ROOT / PAPER).read_text(encoding='utf-8'))
    paper = paper.split(r'\begin{document}', 1)[1]
    tokens = re.compile(r'\\section\{(?P<title>[^}]+)\}'
                        r'|\\begin\{(?P<kind>' + '|'.join(PAPER_KINDS) + r')\}'
                        r'|\\refstepcounter\{thm\}')
    sections, items = [], []
    item_number = 0
    for match in tokens.finditer(paper):
        if match['title']:
            item_number = 0
            sections.append(match['title'])
            continue
        if not match['kind']:
            item_number += 1
            continue
        kind = PAPER_KINDS[match['kind']].capitalize()
        # A citation in the optional heading can itself have a bracketed argument.
        label = re.match(r'\s*(?:\[(?:[^\[\]]|\[[^\]]*\])*\]\s*)?\\label\{([^}]+)\}',
                         paper[match.end():])
        label = label[1] if label else None
        number = OWN_NUMBER.get(label)
        if number is None:
            item_number += 1
            number = f'{len(sections)}.{item_number}'
        items.append((f'{kind} {number}', label))
    return sections, items


def environment(node):
    number = node['number'].rsplit('.', 1)[1]
    kind = node['kind']
    title = node.get('title') or ''
    if '[' in title or ']' in title:
        title = '{' + title + '}'
    if number.isdigit():
        lines = [rf'\setcounter{{theorem}}{{{int(number) - 1}}}']
    else:
        lines = [rf'\renewcommand{{\thetheorem}}{{\thesection.{number}}}']
    lines += [rf'\begin{{{kind}}}[{title}]', rf'\label{{{node["id"]}}}']
    names = [declaration['name'] for declaration in node['declarations']]
    if names:
        lines.append(r'\lean{' + ', '.join(names) + '}')
        # A complete item, or a statement that Lean has while its proof is missing.
        if node['lean_status'] == 'formalized' or node.get('proof'):
            lines.append(r'\leanok')
    if node['uses']:
        lines.append(r'\uses{' + ', '.join(node['uses']) + '}')
    lines.append(node['statement'])
    if node.get('scope_note'):
        heading = {
            'formalized': 'Formalization',
            'partial': 'Partially formalized',
            'assumed': 'Assumed, not proved',
            'not formalized': 'Not formalized',
        }[node['lean_status']]
        lines.extend(['', rf'\emph{{{heading}.}} ' + node['scope_note']])
    lines.append(rf'\end{{{kind}}}')
    if not number.isdigit():
        lines.append(r'\renewcommand{\thetheorem}{\thesection.\arabic{theorem}}')
    if node.get('proof'):
        lines.extend(['', r'\begin{proof}'])
        if node['proof_uses']:
            lines.append(r'\uses{' + ', '.join(node['proof_uses']) + '}')
        if node['lean_status'] == 'formalized':
            lines.append(r'\leanok')
        lines.extend([node['proof'], r'\end{proof}'])
    return '\n'.join(lines)


def generate_content(nodes, sections):
    parts = ['% Generated by blueprint/scripts/check.py --write from nodes.json and sections.json.',
             '% Edit those files to update the blueprint.']
    for section in sections:
        parts.extend(['', rf'\section{{{section["title"]}}}'])
        if section.get('label'):
            parts.append(rf'\label{{{section["label"]}}}')
        parts.append(section['intro'])
        parts.extend('\n' + environment(node) for node in nodes if node['section'] == section['number'])
    return '\n'.join(parts) + '\n'


def check_registry(nodes, sections, errors):
    expected_titles, expected_items = paper_inventory()
    if [s['title'] for s in sections] != expected_titles:
        errors.append('section titles differ from the paper')
    if [s['number'] for s in sections] != list(range(1, len(expected_titles) + 1)):
        errors.append('section numbers differ from the paper')
    actual_items = [(node['number'], node['label']) for node in nodes]
    if actual_items != expected_items:
        missing, extra = Counter(expected_items) - Counter(actual_items), Counter(actual_items) - Counter(expected_items)
        errors.append(f'numbered items differ from the paper: missing {list(missing)}, extra {list(extra)}')
    by_id = {node['id']: node for node in nodes}
    if len(by_id) != len(nodes):
        errors.append('duplicate node ids')
    for node in nodes:
        where = f'node {node["id"]}'
        if not re.fullmatch(r'[A-Za-z0-9:-]+', node['id']):
            errors.append(f'{where}: id must use letters, digits, colons and hyphens')
        if node['kind'] not in KINDS or node['number'].split(' ')[0].lower() != node['kind']:
            errors.append(f'{where}: kind {node["kind"]} does not match {node["number"]}')
        number = re.fullmatch(r'[A-Z][a-z]+ (\d+)\.\d+A?', node['number'])
        if not number or int(number[1]) != node['section']:
            errors.append(f'{where}: {node["number"]} does not match section {node["section"]}')
        if node['lean_status'] not in STATUSES:
            errors.append(f'{where}: unknown status {node["lean_status"]}')
        if (node['lean_status'] == 'not formalized') != (not node['declarations']):
            errors.append(f'{where}: declarations must be empty exactly when not formalized')
        if node['lean_status'] != 'formalized' and not node.get('scope_note'):
            errors.append(f'{where}: a {node["lean_status"]} node needs a scope note')
        if node['proof_uses'] and not node.get('proof'):
            errors.append(f'{where}: proof dependencies need a proof outline')
        for dep in node['uses'] + node['proof_uses']:
            if dep not in by_id:
                errors.append(f'{where}: unknown dependency {dep}')
        for field in FIELDS:
            text = node.get(field) or ''
            commands = re.sub(r'\\[{}]', '', text)
            if commands.count('{') != commands.count('}'):
                errors.append(f'{where}: unbalanced braces in {field}')
            if re.search(r'\\(?:eqref|cite|label|refstepcounter)\b|(?<!\\)%', text):
                errors.append(f'{where}: {field} uses a citation, a label, an equation reference or a comment')
            for target in re.findall(r'\\ref\{([^}]+)\}', text):
                if target not in by_id:
                    errors.append(f'{where}: {field} references unknown node {target}')
    for section in sections:
        for target in re.findall(r'\\ref\{([^}]+)\}', section['intro']):
            if target not in by_id:
                errors.append(f'section {section["number"]}: reference to unknown node {target}')

    visiting, visited = [], set()

    def visit(node_id):
        if node_id in visiting:
            path = visiting[visiting.index(node_id):] + [node_id]
            errors.append('cyclic dependencies: ' + ' -> '.join(path))
            return
        if node_id in visited or node_id not in by_id:
            return
        visiting.append(node_id)
        node = by_id[node_id]
        for dep in node['uses'] + node['proof_uses']:
            visit(dep)
        visiting.pop()
        visited.add(node_id)

    for node_id in by_id:
        visit(node_id)


def check_linked_revision(revision, errors):
    if not re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}', revision):
        errors.append('the linked revision must be a full Git commit hash')
        return
    git = ['git', '--no-optional-locks', '-C', str(ROOT)]
    available = subprocess.run(git + ['cat-file', '-t', revision], capture_output=True, text=True)
    if available.stdout.strip() != 'commit':
        errors.append(f'linked revision {revision} is not available in this checkout')
        return
    diff = subprocess.run(git + ['diff', '--no-ext-diff', '--quiet', revision, '--', *LEAN_SOURCES])
    if diff.returncode:
        errors.append(f'Lean sources or package inputs differ from the linked revision {revision}')


def check_rendered(nodes, registry, errors):
    web = BP / 'web'
    pages = list(web.glob('*.html'))
    graph = web / 'dependency-graph.svg'
    if not (web / 'index.html').is_file() or not graph.is_file():
        errors.append('missing rendered site or dependency graph')
        return
    text = html.unescape('\n'.join(page.read_text(encoding='utf-8') for page in pages))
    for name, target in registry.items():
        if target not in text:
            errors.append(f'missing rendered Lean link: {name}')
    svg = ET.parse(graph).getroot()
    graph_nodes = [g for g in svg.iter() if g.tag.endswith('}g') and g.attrib.get('class') == 'node']
    if len(graph_nodes) != len(nodes):
        errors.append(f'expected {len(nodes)} graph nodes, found {len(graph_nodes)}')
    for group in graph_nodes:
        anchors = [anchor for anchor in group.iter() if anchor.tag.endswith('}a')]
        if not anchors:
            errors.append('unlinked graph node')
        for anchor in anchors:
            href = anchor.attrib.get('{http://www.w3.org/1999/xlink}href', anchor.attrib.get('href', ''))
            link = urlsplit(href)
            target = web / unquote(link.path)
            if link.scheme or not target.is_file() or not link.fragment:
                errors.append(f'graph link without a local statement target: {href}')
            elif not re.search(r'(?:id|name)=["\']' + re.escape(unquote(link.fragment)) + r'["\']',
                               target.read_text(encoding='utf-8')):
                errors.append(f'graph link to a missing statement: {href}')


def same_file(path, expected, errors, regenerate):
    if not path.is_file() or path.read_text(encoding='utf-8') != expected:
        errors.append(f'{path.relative_to(BP)} differs from its inputs; run {regenerate}')


def failed(errors):
    print('\n'.join(errors), file=sys.stderr)
    return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='refresh anchors and generated files')
    parser.add_argument('--revision', help='with --write: commit targeted by this repository’s source links')
    parser.add_argument('--rendered', action='store_true', help='also verify blueprint/web')
    args = parser.parse_args()
    if args.revision and not args.write:
        parser.error('--revision requires --write')

    nodes, sections = load(NODES), load(SECTIONS)
    receipt = load(RECEIPT) if RECEIPT.is_file() else {}
    revision = args.revision or receipt.get('proof_revision')
    if not revision:
        parser.error('supply --write --revision REV to initialize the proof-source manifest')
    errors = []
    check_registry(nodes, sections, errors)
    check_linked_revision(revision, errors)
    common, _ = common_tex(ROOT, nodes, sections)
    same_file(BP / 'src/common.tex', common, errors, 'blueprint/scripts/make_common.py .')
    web = (BP / 'src/web.tex').read_text(encoding='utf-8')
    thms = re.search(r'thms=([A-Za-z+]+)', web)
    if not thms or tuple(thms[1].split('+')) != KINDS:
        errors.append('src/web.tex theorem environments differ; run blueprint/scripts/make_common.py .')
    if errors:
        return failed(errors)

    index, imported = lean_anchors.index()
    committed = lean_anchors.linked_paths(revision)
    registry = {}
    for node in nodes:
        names = set()
        for declaration in node['declarations']:
            name, where = declaration['name'], f'node {node["id"]}'
            if name in names:
                errors.append(f'{where}: duplicate declaration {name}')
            names.add(name)
            if name not in index:
                errors.append(f'{where}: no declaration {name} in this repository')
                continue
            file, line = lean_anchors.resolve(index[name], imported)
            if args.write:
                declaration.update(file=file, line=line)
            saved = (declaration.get('file'), declaration.get('line'))
            if saved != (file, line):
                errors.append(f'{where}: {name} is declared at {file}:{line}')
            elif not lean_anchors.line_matches(file, line, name):
                errors.append(f'{where}: line {file}:{line} does not declare {name}')
            if file not in imported:
                errors.append(f'{where}: {name} is in {file}, which no root module imports')
            if file not in committed:
                errors.append(f'{where}: {name} is in {file}, which is absent at the linked revision')
            registry[name] = lean_anchors.url(file, line, revision)
    if errors:
        return failed(errors)

    content = generate_content(nodes, sections)
    links = ''.join(f'{name}\t{target}\n' for name, target in registry.items())
    fingerprints = {file: hashlib.sha256((ROOT / file).read_bytes()).hexdigest() for file in FINGERPRINTED}
    recorded = {'proof_revision': revision, 'sha256': fingerprints}
    if args.write:
        dump(NODES, nodes)
        CONTENT.write_text(content, encoding='utf-8')
        LINKS.write_text(links, encoding='utf-8')
        dump(RECEIPT, recorded)
    else:
        same_file(CONTENT, content, errors, 'check.py --write')
        same_file(LINKS, links, errors, 'check.py --write')
        if set(receipt.get('sha256', {})) != set(fingerprints):
            errors.append('the proof-source manifest does not list exactly the fingerprinted inputs')
        for file, expected in fingerprints.items():
            if receipt.get('sha256', {}).get(file) != expected:
                errors.append(f'input changed since the blueprint was checked: {file}')

    if args.rendered:
        check_rendered(nodes, registry, errors)
    if errors:
        return failed(errors)
    print(json.dumps({'status': 'PASS', 'nodes': len(nodes),
                      'by_section': {s['number']: sum(n['section'] == s['number'] for n in nodes) for s in sections},
                      'by_status': {s: sum(n['lean_status'] == s for n in nodes) for s in STATUSES},
                      'declarations': len(registry), 'linked_revision': revision,
                      'rendered': args.rendered}))
    return 0


if __name__ == '__main__':
    sys.exit(main())
