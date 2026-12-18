import Diagram
import Uniform
import BorsukUlam
import Scaling

/-!
The argument of the article. Its cited final obstruction is an explicit
premise of `counterexample_of_gelander`. See `Main` for the unconditional
theorem and the separate proof of the obstruction needed for these actions.
-/

open Filter Function GromovHausdorff Chordal
open scoped Topology
namespace FiniteApproximation.SphereRotation
open Logic

variable {α : ℝ}
local instance : Nonempty X := Chordal.nonempty

theorem pseudocompact (α : ℝ) : Pseudocompact (R α) := by
  letI : Nonempty X := Chordal.nonempty
  exact compact_pseudocompact Chordal.diameter fun s a b => ((isometry α s).dist_eq a b).le

/-- After compression the finite generators are genuine isometries. -/
def IsometricPresentation (α : ℝ) : Prop :=
  ∃ (B : ℕ → Type) (_d : ∀ i, MetricSpace (B i)) (_fin : ∀ i, Finite (B i))
    (_ne : ∀ i, Nonempty (B i)) (U : Ultrafilter ℕ) (π : ((i : ℕ) → B i) → X)
    (g : ∀ i, Fin 2 → B i → B i), Presents U π ∧
    (∀ i s, Bijective (g i s) ∧ Isometry (g i s)) ∧ ∀ s, Lifts π (fun i => g i s) (R α s)

theorem compression (hp : Pseudofinite (R α)) : IsometricPresentation α := by
  classical
  letI : Nonempty X := Chordal.nonempty
  have hs : ∀ s, Short (R α s) := fun s a b => ((isometry α s).dist_eq a b).le
  obtain ⟨A, d, fin, ne, U, π, G, _, hd, P, hG, hl⟩ :=
    presentation hs (hp.netModels Chordal.diameter)
  choose e he hfix using fun i => least_idempotent (G i)
  have he0 := word_loss_zero (P.uniform_max hd Chordal.sphere_gap hG hl (isometry α))
    (v := e) (fun i => (he i).1)
  have heπ : ∀ a, π (fun i => e i (a i)) = π a := by
    intro a
    apply Eq.symm
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    exact le_of_tendsto_of_tendsto (P.metric a (fun i => e i (a i))) he0
      (Eventually.of_forall fun i => move_le_loss (hfix i) (a i))
  refine ⟨fun i => Set.range (e i), fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, U, fun x => π (fun i => (x i).val),
    fun i s => compressed (e i) (G i s), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := P.onto x
    exact ⟨fun i => ⟨e i (a i), a i, rfl⟩, heπ a⟩
  · exact fun a b => P.metric (fun i => (a i).val) (fun i => (b i).val)
  · exact fun i s => ⟨compressed_bij (he i) (.generator s),
      compressed_isometry (he i) (.generator s) (hG i)⟩
  · exact fun s a => (heπ (fun i => G i s (a i).val)).trans (hl s (fun i => (a i).val))

/-- The finite homogeneous approximants can be taken from the finite orbits. -/
theorem approximants (h : Irrational α) (P : IsometricPresentation α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Type) (_d : MetricSpace Y) (_fin : Finite Y) (_ne : Nonempty Y),
      Homogeneous Y ∧ ghDist X Y < ε := by
  letI : Nonempty X := Chordal.nonempty
  obtain ⟨B, d, fin, ne, U, π, g, Q, hi, hl⟩ := P
  obtain ⟨p, hp⟩ := Q.onto north
  have H := Q.restrictOrbit hl p (by rw [hp]; exact dense h)
  obtain ⟨i, hi'⟩ := (H.gh hε).exists
  exact ⟨orbit (g i) (p i), inferInstance, inferInstance, inferInstance,
    orbit_homogeneous _ _ (hi i), hi'⟩

/-- The precise instance of Gelander, Corollary 1.3 and Remark 1.5(2),
used in the paper. -/
def GelanderSphere : Prop :=
  letI : Nonempty X := Chordal.nonempty
  ¬ ∃ (Y : ℕ → Type) (_d : ∀ i, MetricSpace (Y i)) (_fin : ∀ i, Finite (Y i))
    (_ne : ∀ i, Nonempty (Y i)), (∀ i, Homogeneous (Y i)) ∧
    Tendsto (fun i => ghDist X (Y i)) atTop (𝓝 0)

theorem counterexample_of_gelander (gel : GelanderSphere) (h : Irrational α) :
    Pseudocompact (R α) ∧ ¬ Pseudofinite (R α) := by
  letI : Nonempty X := Chordal.nonempty
  refine ⟨pseudocompact α, fun hp => gel ?_⟩
  choose Y d fin ne hom hdist using fun n : ℕ =>
    approximants h (compression hp) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨Y, d, fin, ne, hom, tendsto_const_nhds.squeeze
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => by
      obtain ⟨_, _, _, _, he⟩ := ghDist_eq_hausdorffDist X (Y n)
      rw [he]
      exact Metric.hausdorffDist_nonneg)
    (fun n => (hdist n).le)⟩

#print axioms compression
#print axioms approximants
#print axioms counterexample_of_gelander

end FiniteApproximation.SphereRotation
