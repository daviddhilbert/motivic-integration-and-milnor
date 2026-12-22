# Adapted from daviddhilbert/special-transformations (MIT), via the ACVF-QE, Fubini-theorems and
# diamond-integral blueprints; see blueprint/README.md.
"""Render a clickable dependency graph for local file previews."""

import json
import re
from pathlib import Path
from textwrap import fill

from plasTeX.PackageResource import PackagePreCleanupCB
from plastexdepgraph.Packages.depgraph import DepGraph

REGISTRY = {
    node['id']: node
    for node in json.loads((Path(__file__).parent.parent / 'nodes.json').read_text())
}
plain_dot = DepGraph.to_dot


def numbered_dot(graph, shapes):
    """Label the nodes by their number in the paper and, unless complete, Lean status."""
    dot = plain_dot(graph, shapes)
    for node in graph.nodes:
        entry = REGISTRY[node.id]
        label = entry['number']
        if entry['lean_status'] != 'formalized':
            label += rf"\n({entry['lean_status']})"
        dot.get_node(node.id).attr.update(label=label)
    return dot


DepGraph.to_dot = numbered_dot


def render_graph(document):
    graph = document.userdata["dep_graph"]["graphs"][document]
    dot = graph.to_dot(document.userdata["dep_graph"]["shapes"]).tred()
    dot.graph_attr.update(bgcolor="white", pad="0.2")
    dot.node_attr.update(fontname="sans-serif", fontsize="10")
    for node in graph.nodes:
        entry = dot.get_node(node.id)
        title = node.attributes["title"].textContent.strip()
        title = re.sub(r"(?<=[a-z])(?=\d)", " ", title)  # plasTeX drops the ties
        label = entry.attr["label"]
        if title:
            label += "\n" + fill(title, width=30)
        entry.attr.update(label=label, URL=str(node.url))

    output = "dependency-graph.svg"
    dot.write("dependency-graph.dot")
    dot.draw(output, prog="dot")
    return [output, "dependency-graph.dot"]


def ProcessOptions(options, document):
    data = document.userdata["dep_graph"]
    data.setdefault("shapes", {"definition": "box"}).update(notation="box")
    document.addPackageResource(PackagePreCleanupCB(data=render_graph))
