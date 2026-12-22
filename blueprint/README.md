# Blueprint

This blueprint follows the revised version, in [`paper/`](../paper), of Sections 1–4 of *Motivic
integration and Milnor fiber* ([arXiv:1810.03561](https://arxiv.org/abs/1810.03561)). It includes every numbered item of Sections 2–4; the Introduction has
none. Each node links first to the Lean statement of the item in the paper's form, in the namespace
`MotivicMilnor.Section<N>.Paper`, and then to a few underlying declarations.

The Lean status of a node is

- `formalized` when that statement says what the paper says, exactly or by a faithful encoding;
- `partial` when a part of the item is missing in Lean;
- `assumed` when Lean states the result and takes it as a hypothesis;
- `not formalized` when nothing is stated in Lean.

A scope note says how the Lean statement reads the paper where the text leaves a choice, what is
missing, and which results of the literature enter as hypotheses. The assumed items are Remark 3.11
and Theorem 3.23, the virtual Poincaré polynomial over the real numbers and over a real closed
field. A check mark on the site means that the whole item is formalized.

## Files

- `nodes.json` records the paper's numbering, statements, proof outlines, dependencies, Lean
  status and source anchors.
- `sections.json` contains the section titles and introductions.
- `src/common.tex` is generated from the paper's preamble. `src/content.tex` and
  `src/source-links.tsv` are generated from the registry and section introductions.
- `proof-source-manifest.json` records the commit used for the source links, and fingerprints of
  the paper and of the section package inputs.

## Build and check

Run the commands from the repository root. The source check needs only Python 3 and a Git checkout
that contains the linked commit.

```sh
python3 blueprint/scripts/check.py
```

It compares the nodes with the numbered items of the paper and verifies their dependency graph,
the generated files and the input fingerprints. It checks that each linked declaration is at the
recorded file and line, in a module reachable from `MilnorSection2`, `MilnorSection3` or
`MilnorSection4`, and that the local Lean sources are those of the linked commit.

After editing the registry or the section introductions, regenerate the macros, TeX and links and
refresh the anchors and fingerprints.

```sh
python3 blueprint/scripts/make_common.py .
python3 blueprint/scripts/check.py --write
python3 blueprint/scripts/check.py
```

Use `--write --revision <commit>` to move the source links to a commit whose Lean sources and
package inputs match the checkout.

To render locally, install Graphviz with its development headers and the Python dependencies, then
build and check the site.

```sh
python3 -m pip install -r blueprint/requirements.txt
mkdir -p blueprint/web
(cd blueprint/src && plastex -c plastex.cfg web.tex)
python3 blueprint/scripts/check.py --rendered
```

Open `blueprint/web/index.html` to browse the statements and the dependency graph.
`blueprint/src/print.tex` is the print version. The [workflow](../.github/workflows/blueprint.yml)
runs the source and rendered checks on pushes to `main` that touch the inputs, and publishes the
site through GitHub Pages.

## Attribution

The scaffold adapts the blueprint of
[Fourier-ACVF](https://github.com/daviddhilbert/Fourier-ACVF/tree/main/blueprint), which credits
diamond-integral, Fubini-theorems, ACVF-QE and special-transformations. The clickable graph helper
in `src/dependency_graph.py` retains its MIT notice. The renderer is Patrick Massot's
`leanblueprint` 0.0.20.

The statements and proof outlines are drawn from that revised version.
