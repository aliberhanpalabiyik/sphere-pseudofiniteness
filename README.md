# Two rotations of the sphere and pseudofiniteness

[Read the paper](paper/sphere.pdf) · [Compare the proof with Lean](PROOF_MAP.md) · [Inspect the theorem](Main.lean#L20-L23) · [Run the checks](#check-the-proof)

Can a sentence of continuous logic vanish in every finite structure of a given signature yet be positive in a compact one? **Yes.** Give the unit sphere in three dimensions half the Euclidean chordal distance. Name two rotations through the same irrational fraction of a turn about perpendicular axes. Require each function to be nonexpansive in every model. The resulting structure is compact, pseudocompact and not pseudofinite.

The point of the example is the fixed continuity requirement. A finite net can approximate the sphere, but rounding an isometry to the net can increase a distance. The proof shows that even allowing arbitrary finite metric spaces cannot solve this problem for the two rotations together.

## Follow the argument

| In the [article](paper/sphere.tex) | Key step | Lean entry points |
| --- | --- | --- |
| §1 · Introduction | Identify the signature, the normalized metric and the dense orbit. | [Logic](Logic.lean) · [Scaling](Scaling.lean) · [Rotations](Rotations.lean) |
| §2 · Finite models and distance loss | Construct the finite models from sentences and prove the sphere’s distortion gap. | [Diagram](Diagram.lean) · [Presentation](Presentation.lean) · [Borsuk–Ulam](BorsukUlam.lean) |
| §3 · From long words to isometries | Control the maximum over all words, then retract each finite space onto a minimum-size image. | [Uniform control](Uniform.lean#L81-L132) · [Compression](Article.lean#L31-L56) |
| §4 · A finite homogeneous approximation | Use finite orbits to obtain a forbidden Gromov–Hausdorff limit. | [Approximation](Article.lean#L58-L90) · [Sphere obstruction and conclusion](Main.lean#L10-L23) |

The paper cites Borsuk–Ulam and Gelander. Lean proves the two instances it needs. In particular, [the premise in the reduction](Article.lean#L71-L90) is discharged in [Main.lean](Main.lean). The [proof comparison](PROOF_MAP.md) records where Lean uses an equivalent argument or supplies more detail.

The short closing remark about **one rotation** is a separate mathematical observation. The main theorem does not depend on it. The [audit of the counterexample](Audit.lean) covers the two-rotation result.

## Check the proof

Install [Git](https://git-scm.com/) and [elan](https://github.com/leanprover/elan). You need read access to this private repository and a GitHub sign-in that works with Git. From a terminal, run

```sh
git clone https://github.com/aliberhanpalabiyik/sphere-pseudofiniteness.git
cd sphere-pseudofiniteness
lake exe cache get
lake build
lake env lean Audit.lean
```

If you already have the repository, start with `lake exe cache get` in its root directory. The cache command fetches compiled dependencies. The first build compiles all 20 project modules. Subsequent builds reuse unchanged outputs. For a clean check, clone into a new directory and repeat the commands there.

- **Versions.** [lean-toolchain](lean-toolchain) selects Lean 4.24.0. [lake-manifest.json](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and its dependencies. Use the committed manifest when reproducing the proof.
- **Expected result.** Lake reports `Build completed successfully`. [Audit.lean](Audit.lean) prints the result for every irrational parameter and checks the concrete choice $\sqrt{2}-1$ without hypotheses.
- **Axiom checks.** The default build checks the axiom lists of the sphere obstruction, the main theorem and the concrete example. A change to any list fails the build. The expected list is `[propext, Classical.choice, Quot.sound]`.

## Build the paper

The [PDF](paper/sphere.pdf) is included. To reproduce it from the [standalone source](paper/sphere.tex), use pdfLaTeX with TeX Live, including the Palatino fonts, `microtype`, `titlesec` and `fancyhdr`. From the repository root, create `.build` if needed and run pdfLaTeX twice to resolve cross-references.

```sh
mkdir .build
pdflatex -interaction=nonstopmode -halt-on-error "-output-directory=.build" paper/sphere.tex
pdflatex -interaction=nonstopmode -halt-on-error "-output-directory=.build" paper/sphere.tex
```

Open `.build/sphere.pdf`. The included version was built with TeX Live 2025. Metadata can differ across builds.
