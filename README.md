# Two rotations of the sphere and pseudofiniteness

[Read the paper](paper/sphere.pdf) · [Compare the proof with Lean](PROOF_MAP.md) · [Inspect the theorem](PaperCheck.lean#L82-L88) · [Run the checks](#check-the-proof) · [AI use](#declaration-of-ai-use)

**Must every pseudocompact metric structure be pseudofinite?** Goldbring and Cifú Lopes proved this for languages with only predicates and constants and [conjectured it for every signature](https://arxiv.org/pdf/1109.2246#page=13). This project gives a counterexample with two unary functions.

On the unit sphere in three dimensions, take half the Euclidean distance and name two rotations through the same irrational fraction of a turn about perpendicular axes. Require each function to be nonexpansive in every model. The resulting structure is compact, hence pseudocompact. We prove that it is **not pseudofinite**. Equivalently, some continuous sentence vanishes in every finite structure of this signature but is positive on the sphere.

The point of the example is the fixed continuity requirement. A finite net can approximate the sphere, but rounding an isometry to the net can increase a distance. The proof shows that even allowing arbitrary finite metric spaces cannot solve this problem for the two rotations together.

## Declaration of AI use

OpenAI Codex assisted with the literature review, the development and checking of mathematical arguments, the writing and testing of the Lean 4 formalization, and the drafting and revision of the article and documentation. The [proof comparison](PROOF_MAP.md) distinguishes the statements checked by Lean from the mathematical explanations and historical claims in the text.

## Follow the argument

| In the [article](paper/sphere.tex) | Key step | Lean entry points |
| --- | --- | --- |
| §1 · Introduction | State the conjecture, specify the structure and find a dense orbit. | [Logic](Logic.lean) · [Scaling](Scaling.lean) · [Rotations](Rotations.lean) |
| §2 · Finite models and distance loss | Construct the finite models from sentences and prove the sphere’s distortion gap. | [Diagram](Diagram.lean) · [Presentation](Presentation.lean) · [Borsuk–Ulam](BorsukUlam.lean) |
| §3 · From long words to isometries | Control the maximum over all words, then retract each finite space onto a minimum-size image. | [Uniform control](Uniform.lean#L81-L132) · [Compression](Article.lean#L31-L56) |
| §4 · A finite homogeneous approximation | Use finite orbits to obtain a forbidden Gromov–Hausdorff limit. | [Approximation](Article.lean#L58-L91) · [Sphere obstruction and conclusion](Main.lean#L10-L23) |

The paper cites Borsuk–Ulam and Gelander. Lean proves the two instances it needs. In particular, [the premise in the reduction](Article.lean#L71-L91) is discharged in [Main.lean](Main.lean). The [line-by-line comparison](PROOF_MAP.md) covers 79 passages, including the closing remark. [PaperCheck.lean](PaperCheck.lean#L10-L95) verifies that scaling to the unit sphere with half the chordal distance preserves every sentence value.

## Why one rotation cannot give this counterexample

A rotation fixes a pole, so every point of an orbit stays the same distance from that pole. [No forward orbit is dense](OneRotation.lean#L55-L73). This explains why the argument in §4 needs both rotations.

The [closing remark](paper/sphere.tex#L327-L336) proves more. **For any axis and angle, the sphere with one named rotation is pseudofinite.** Approximate the angle by rational turns and close a finite net under one period of the approximating rotation. Its restriction to the resulting finite set preserves distances exactly. The [proof comparison](PROOF_MAP.md#one-rotation) explains why these finite models recover the values of all sentences.

Lean checks [arbitrary axes and angles](OneRotation.lean#L34-L46) and [each of the two named rotations separately](OneRotation.lean#L48-L53). The [definition of pseudofiniteness](Logic.lean#L87-L94) uses `Unit` for one unary symbol and `Fin 2` for the pair.

Closing a net under one rotation need not make it invariant under the other. If common finite models satisfied the [net estimates](Presentation.lean#L16-L24) for both rotations at every scale, [transfer](Transfer.lean#L97-L108) would make the pair pseudofinite, contradicting the theorem.

## Check the proof

Install [Git](https://git-scm.com/) and [elan](https://github.com/leanprover/elan). You need read access to this private repository and a GitHub sign-in that works with Git. From a terminal, run

```sh
git clone https://github.com/aliberhanpalabiyik/sphere-pseudofiniteness.git
cd sphere-pseudofiniteness
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

If you already have the repository, start with `lake exe cache get` in its root directory. The cache command fetches compiled dependencies. The first build compiles all 26 project modules. Subsequent builds reuse unchanged outputs. For a clean check, clone into a new directory and repeat the commands there.

- **Versions.** [lean-toolchain](lean-toolchain) selects Lean 4.24.0. [lake-manifest.json](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and its dependencies. Use the committed manifest when reproducing the proof.
- **Expected result.** Lake reports `Build completed successfully`. [Audit.lean](Audit.lean) prints the result for every irrational parameter and checks the concrete choice $\sqrt{2}-1$ without hypotheses. It also prints the one-rotation results, which require no irrationality assumption. The build runs the normalized unit-sphere checks automatically.
- **Axiom checks.** The default build checks nine axiom lists. [Audit.lean](Audit.lean#L19-L45) covers the sphere obstruction, the main theorem, the concrete example and the four one-rotation results. [PaperCheck.lean](PaperCheck.lean#L99-L105) checks the theorem and each individual rotation on the normalized unit sphere. A change to any list fails the build. The expected list is `[propext, Classical.choice, Quot.sound]`.

## Build the paper

The [PDF](paper/sphere.pdf) is included. To reproduce it from the [standalone source](paper/sphere.tex), use pdfLaTeX with TeX Live, including the Palatino fonts, `microtype`, `titlesec` and `fancyhdr`. From the repository root, create `.build` if needed and run pdfLaTeX twice to resolve cross-references.

```sh
mkdir .build
pdflatex -interaction=nonstopmode -halt-on-error "-output-directory=.build" paper/sphere.tex
pdflatex -interaction=nonstopmode -halt-on-error "-output-directory=.build" paper/sphere.tex
```

Open `.build/sphere.pdf`. The included version was built with TeX Live 2025. Metadata can differ across builds.
