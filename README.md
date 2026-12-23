# Motivic integration and Milnor fiber

Lean 4 formalization of Sections 2–4 of the paper of G. Fichou and Y. Yin, *Motivic integration
and Milnor fiber*, J. Eur. Math. Soc. 24 (2022), no. 5, 1617–1678
([doi:10.4171/jems/1123](https://doi.org/10.4171/jems/1123),
[arXiv:1810.03561](https://arxiv.org/abs/1810.03561)). The paper constructs
the real motivic Milnor fiber of a polynomial through Hrushovski–Kazhdan integration over the real
Puiseux field and relates it to the Euler characteristics of the topological Milnor fibers by means
of T-convex integration. Section 5 of the arXiv version (the Thom–Sebastiani formula) is a separate
project.

## Paper

The formalization follows a revised version of Sections 1–4, which is in [`paper/`](paper)
([PDF](paper/motivic-milnor-fiber.pdf), [LaTeX source](paper/motivic-milnor-fiber.tex)). In it
errors and gaps of the arXiv version are corrected, and cross-sections are replaced by finite Kummer
coordinates, as in the formalized Forey–Yin papers. Its numbering agrees with the arXiv version,
except that the statements 3.7–3.9 are deleted (their numbers are kept) and a new Lemma 3.27A is
added.

The [`blueprint/`](blueprint)
([website](https://daviddhilbert.github.io/motivic-integration-and-milnor/)) lists every numbered
statement of Sections 2–4 with an outline of its proof, its dependencies, its Lean declarations and
its status.

## Layout

There is one Lake package for each section of the paper, in Lean 4.35.0 with Mathlib.

| Folder | Section of the paper | Library |
| --- | --- | --- |
| [`section 1`](section%201) | Introduction (nothing to formalize) | |
| [`section 2`](section%202) | Hrushovski–Kazhdan style integration | `MilnorSection2` |
| [`section 3`](section%203) | Motivic Milnor fiber | `MilnorSection3` |
| [`section 4`](section%204) | In T-convex valued fields | `MilnorSection4` |

Each package requires the previous one. Section 2 requires Mathlib and
[diamond-integral](https://github.com/daviddhilbert/diamond-integral) at release
formalization-v1.0 (commit `91e323d`), the formalization of Forey and Yin's bounded integral,
which brings the revisions it pins of ACVF-QE, special-transformations, hilbert-mathlib,
integration-in-ACVF and Fubini-theorems. Section 4 also requires the four packages of
[generalized-Euler](https://github.com/daviddhilbert/generalized-Euler) at tag v1.0.4, the
formalization of Yin's first T-convex paper.

## Building

Build everything from the `section 4` folder:

```sh
cd "section 4"
lake env true                                   # fetch the dependencies
python3 ../scripts/ge_explicit_globs.py .lake/packages
lake exe cache get
lake build MilnorSection2 MilnorSection3 MilnorSection4
```

The second command works around a clash of library names: special-transformations and
generalized-Euler both have libraries `Section3`, `Section4` and `Section5`, and Lake would assign
the modules of the former to the libraries of the latter. The script gives the generalized-Euler
libraries explicit module lists in the fetched packages; no Lean file changes. For the same reason,
check single files with `lake lean <file>` or `lake build <Module>`, not with `lake env lean`.

The axiom audit checks that every declaration of the three libraries uses only `propext`,
`Classical.choice` and `Quot.sound`. Run it from the repository root after building:

```sh
python3 scripts/axiom_audit.py "section 2" "section 3" "section 4"
```

Continuous integration runs the build and the audit on every push.

## Status

Sections 2–4 are formalized. There is no `sorry`, and every declaration passes the axiom audit. Each
section README has a table from the items of the paper to their Lean declarations, and says where a
passage is not stated. The paper statements are restated in the `PaperStatements` modules
of each package, in the namespaces `MotivicMilnor.Section2.Paper` to `MotivicMilnor.Section4.Paper`.

- **Section 2** takes no hypothesis from the literature. Remark 2.10 needs the homomorphism Θ of
  Section 3 and is proved in the `section 3` package.
- **Section 3** takes some results as named hypotheses, collected in the structure
  `Section3Literature` with a source for each. No result that the paper proves is among them. They
  include the presentation of the Grothendieck group of varieties by smooth projective varieties and
  blow-ups, resolution of singularities, the theorems on semialgebraic homology, and Tarski's
  quantifier elimination for real closed fields. Theorem 3.23 (the virtual Poincaré polynomial over
  every real closed field) is proved from them, and so is the theorem of McCrory and Parusiński over R
  in Remark 3.11.
- **Section 4** takes the structure `Section4Literature`, which contains that of Section 3, the named
  inputs of generalized-Euler, three results of van den Dries on semialgebraic sets, and one
  consequence of work of Milnor, Hamm and Lê and Poincaré duality, used only in Theorem 4.23: the boundary of the
  complex topological Milnor fiber has Euler characteristic 0. Remark 4.10 takes one more, that the
  Euler characteristics with and without compact supports agree on complex varieties.

## Licence

Everything in this repository, including the paper and the blueprint, is licensed under the
[Apache License 2.0](LICENSE), except `blueprint/src/dependency_graph.py`, which keeps its MIT notice.
