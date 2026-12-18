import Chordal
import Rotations

/-!
# The rotations on the unit sphere

The map `Chordal.rescale` preserves the normalized chordal distances, carries
the north pole to `north`, and intertwines the two named rotations.
-/

noncomputable section

open Chordal

namespace FiniteApproximation.SphereRotation

def unitNorth : UnitSphere :=
  ⟨!₂[(0 : ℝ), 0, 1], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 = _
    norm_num⟩

def unitR (α : ℝ) (i : Fin 2) (x : UnitSphere) : UnitSphere :=
  ⟨rotate i (angle α) x.val, by
    apply Metric.mem_sphere.mpr
    rw [← rotate_origin i (angle α), (rotate_isometry i (angle α)).dist_eq]
    exact Metric.mem_sphere.mp x.property⟩

theorem rescale_unitNorth : rescale unitNorth = north := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • !₂[(0 : ℝ), 0, 1] = !₂[(0 : ℝ), 0, 1 / 2]
  apply PiLp.ext
  intro j
  fin_cases j <;> simp

theorem rescale_unitR (α : ℝ) (i : Fin 2) (x : UnitSphere) :
    rescale (unitR α i x) = R α i (rescale x) := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • rotate i (angle α) x.val = rotate i (angle α) ((1 / 2 : ℝ) • x.val)
  apply PiLp.ext
  intro j
  by_cases hi : i = 0 <;> fin_cases j <;> simp [rotate, hi] <;> ring

theorem unitR_preserves_dist (α : ℝ) (i : Fin 2) (x y : UnitSphere) :
    (1 / 2 : ℝ) * ‖(unitR α i x : E) - (unitR α i y : E)‖ =
      (1 / 2 : ℝ) * ‖(x : E) - (y : E)‖ := by
  rw [← rescale_dist, ← rescale_dist, rescale_unitR, rescale_unitR, (isometry α i).dist_eq]

theorem unit_dense {α : ℝ} (h : Irrational α) (x : UnitSphere) (δ : ℝ) (hδ : 0 < δ) :
    ∃ v, Word (unitR α) v ∧ (1 / 2 : ℝ) * ‖(x : E) - (v unitNorth : E)‖ < δ := by
  obtain ⟨w, hw, hdist⟩ := dense h (rescale x) δ hδ
  have lift : ∃ v, Word (unitR α) v ∧ rescale (v unitNorth) = w north := by
    clear hdist
    induction hw with
    | empty => exact ⟨id, .empty, rescale_unitNorth⟩
    | step i _ ih =>
      obtain ⟨v, hv, he⟩ := ih
      exact ⟨_, .step i hv, (rescale_unitR α i _).trans (congrArg (R α i) he)⟩
  obtain ⟨v, hv, he⟩ := lift
  refine ⟨v, hv, ?_⟩
  rwa [← rescale_dist, he]

#print axioms unitR_preserves_dist
#print axioms unit_dense

end FiniteApproximation.SphereRotation
