# Build and verify

Verify the distribution from its root.

```sh
sha256sum -c --strict SHA256SUMS
```

## Paper

The source uses pdfLaTeX, BibTeX, AMS-LaTeX, AMS fonts and hyperref.
From the distribution root, build in a writable copy of `source/` with
TeX Live 2023.

```sh
cd source
export TZ=UTC SOURCE_DATE_EPOCH=1796428800 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -interaction=nonstopmode main.tex
bibtex main
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
cmp main.pdf ../main.pdf
```

The included `lean-digest.tex` identifies the attached, frozen formalization
archive cited on the paper's data availability page. [Archive](assets/integer-powers-lifted-congruence-lean.tar.gz)

## Lean

From the distribution root, with Elan and Git installed, run the following.

```sh
cd lean
sha256sum -c --strict SOURCE-SHA256SUMS
lake exe cache get
lake build
lake build Solution
lake env lean SolutionAxioms.lean
lake env leanchecker LiftedCongruence.Main
lake env leanchecker LiftedCongruence.IntegerBoxCounts
```

For a Comparator replay, build the explicit Challenge target and run
Comparator on a Linux host with Bubblewrap. The Challenge target has an
intentional placeholder warning.

```sh
lake build Challenge
lake comparator --config comparator.json
```

The Palomar runner separately exports the Mathlib-only Challenge under an
isolated module name. It compares that export with the Solution export and
checks the latter with independent proof kernels. [Lean package instructions](lean/README.md)
