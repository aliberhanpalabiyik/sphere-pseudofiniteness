# Two rotations of the sphere and pseudofiniteness

Equip the unit two-sphere with half the Euclidean chordal distance. Name two rotations through the same irrational fraction of a turn about perpendicular axes, each with the identity modulus of continuity. This compact structure is pseudocompact and fails pseudofiniteness.

[Read the paper](paper/sphere.pdf) · [TeX source](paper/sphere.tex) · [Line-by-line proof comparison](PROOF_MAP.md) · [Main theorem](Main.lean) · [Explicit example and axiom checks](Audit.lean)

## The proof

The decisive step is uniform control of words whose lengths may grow with the finite model. A nonexpansive map of the sphere either preserves distances or collapses antipodes. This gap lets us compress the finite models to isometric actions. A dense orbit would then make the sphere a limit of finite homogeneous metric spaces.

[Article.lean](Article.lean) formalizes this reduction from the sentence definition of pseudofiniteness. [Main.lean](Main.lean) supplies the sphere case of Gelander’s obstruction and applies the reduction. Lean also proves the required [Borsuk–Ulam theorem](BorsukUlam.lean). Neither cited result is an additional axiom.

The formal language has one metric sort and two unary functions. The metric space used in Lean is the sphere of radius one half. [Scaling.lean](Scaling.lean) checks that the change of scale preserves the normalized distances and intertwines the rotations. The main result holds for every irrational parameter. [Audit.lean](Audit.lean) checks the choice $\sqrt{2}-1$ with no hypotheses.

## Reproduce the Lean build

With Git and [elan](https://github.com/leanprover/elan) installed, run the following in a fresh checkout. The repository is private and requires read access.

```sh
git clone https://github.com/aliberhanpalabiyik/sphere-pseudofiniteness.git
cd sphere-pseudofiniteness
lake exe cache get
lake build
```

[lean-toolchain](lean-toolchain) selects Lean 4.24.0. [lake-manifest.json](lake-manifest.json) locks Mathlib at [f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and pins its transitive dependencies. The cache command downloads compiled dependencies. Lake builds every project module from source.

For the theorem statements and axiom report, run `lake env lean Audit.lean`. The default build also checks these lists with `#guard_msgs`. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. An explicit theorem premise is distinct from an axiom. In particular, the premise of `counterexample_of_gelander` is discharged by `gelander_sphere` in [Main.lean](Main.lean).

## Rebuild the article

Use pdfLaTeX with the standard TeX Live packages including Palatino and microtype. From the repository root, run

```sh
mkdir .build
pdflatex -interaction=nonstopmode -halt-on-error "-output-directory=.build" paper/sphere.tex
pdflatex -interaction=nonstopmode -halt-on-error "-output-directory=.build" paper/sphere.tex
```

The second pass resolves cross-references. The result is `.build/sphere.pdf`. The included PDF was built with TeX Live 2025. PDF metadata can vary across builds.
