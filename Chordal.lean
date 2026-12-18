import FiniteApproximation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The normalized two-sphere

We rescale the points by one half. This realizes the normalized chordal
metric as the subspace metric on the sphere of radius one half.
-/

noncomputable section
open FiniteApproximation Metric

namespace Chordal

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev UnitSphere := sphere (0 : Space) 1
abbrev Sphere := sphere (0 : Space) (1 / 2)

theorem compact : CompactSpace Sphere := inferInstance

theorem nonempty : Nonempty Sphere :=
  (NormedSpace.sphere_nonempty.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)).coe_sort

/-- The change of scale from the unit sphere to our metric space. -/
def rescale : UnitSphere ≃ₜ Sphere where
  toFun x := ⟨(1 / 2 : ℝ) • (x : Space), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs]
    norm_num⟩
  invFun x := ⟨(2 : ℝ) • (x : Space), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs]
    norm_num⟩
  left_inv x := Subtype.ext (by change (2 : ℝ) • (1 / 2 : ℝ) • (x : Space) = _
                                rw [smul_smul]; norm_num)
  right_inv x := Subtype.ext (by change (1 / 2 : ℝ) • (2 : ℝ) • (x : Space) = _
                                 rw [smul_smul]; norm_num)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rescale_neg (x : UnitSphere) : rescale (-x) = -rescale x :=
  Subtype.ext (smul_neg (1 / 2 : ℝ) (x : Space))

theorem rescale_dist (x y : UnitSphere) :
    dist (rescale x) (rescale y) = (1 / 2 : ℝ) * ‖(x : Space) - (y : Space)‖ := by
  change dist ((1 / 2 : ℝ) • (x : Space)) ((1 / 2 : ℝ) • (y : Space)) = _
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]

theorem sum_sq (x y : Sphere) : dist x y ^ 2 + dist x (-y) ^ 2 = 1 := by
  have h := parallelogram_law_with_norm ℝ (x : Space) (y : Space)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h
  change dist (x : Space) (y : Space) ^ 2 + dist (x : Space) (-(y : Space)) ^ 2 = 1
  rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add, sq, sq, add_comm, h]
  norm_num

theorem diameter (x y : Sphere) : dist x y ≤ 1 := by
  nlinarith [sum_sq x y, sq_nonneg (dist x (-y))]

theorem antipode (x y : Sphere) : 1 ≤ dist x y ↔ y = -x := by
  constructor
  · intro h
    have eq := sum_sq y x
    rw [dist_comm y x, le_antisymm (diameter x y) h] at eq
    exact dist_eq_zero.mp (by nlinarith)
  · rintro rfl
    have eq := sum_sq x (-x)
    rw [neg_neg, dist_self] at eq
    nlinarith [dist_nonneg (x := x) (y := -x)]

/-- The two-dimensional Borsuk–Ulam theorem, in the coordinates of the article. -/
def BorsukUlam : Prop :=
  ∀ f : UnitSphere → Plane, Continuous f → ∃ x, f x = f (-x)

theorem collision (bu : BorsukUlam) (F : Sphere → Sphere) (hF : Short F)
    (hs : ¬ Function.Surjective F) : ∃ x, F x = F (-x) := by
  unfold Function.Surjective at hs
  push_neg at hs
  obtain ⟨v, hv⟩ := hs
  have hLip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa using hF x y
  letI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' 2 (rescale.symm v)
  let u := rescale.symm ∘ F ∘ rescale
  have hu : Continuous u := rescale.symm.continuous.comp (hLip.continuous.comp rescale.continuous)
  have he (x) : u x ∈ e.source := by
    simp [e, u, hv]
  obtain ⟨x, hx⟩ := bu (e ∘ u) (e.continuousOn.comp_continuous hu he)
  have h := rescale.symm.injective (e.injOn (he x) (he (-x)) hx)
  exact ⟨rescale x, by rw [← rescale_neg]; exact h⟩

theorem gap (bu : BorsukUlam) : Gap Sphere 1 :=
  chordal_gap Neg.neg antipode sum_sq (collision bu)

#print axioms rescale_dist
#print axioms diameter
#print axioms gap

end Chordal
