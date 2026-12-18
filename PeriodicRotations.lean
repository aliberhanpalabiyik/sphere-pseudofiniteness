import Rotations

/-!
# Approximating a rotation by periodic rotations

A rational fraction of a turn has finite additive order in the angle
circle. Joint continuity on the compact product of the angle circle and
the sphere makes the approximation uniform in the point of the sphere.
-/

open Real

namespace FiniteApproximation.SphereRotation

theorem continuous_turn (i : Fin 2) :
    Continuous (fun p : Angle × X => turn i p.1 p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Angle × X => rotate i p.1 p.2.val)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  have hc : Continuous (fun p : Angle × X => p.1.cos) :=
    Angle.continuous_cos.comp continuous_fst
  have hs : Continuous (fun p : Angle × X => p.1.sin) :=
    Angle.continuous_sin.comp continuous_fst
  have hx (k : Fin 3) : Continuous (fun p : Angle × X => p.2.val k) :=
    (PiLp.continuous_apply 2 _ k).comp (continuous_subtype_val.comp continuous_snd)
  fin_cases i <;> fin_cases j
  · exact hx 0
  · exact (hc.mul (hx 1)).sub (hs.mul (hx 2))
  · exact (hs.mul (hx 1)).add (hc.mul (hx 2))
  · exact (hc.mul (hx 0)).sub (hs.mul (hx 1))
  · exact (hs.mul (hx 0)).add (hc.mul (hx 1))
  · exact hx 2

theorem iterate_turn (i : Fin 2) (t : Angle) (n : ℕ) (x : X) :
    (turn i t)^[n] x = turn i (n • t) x := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, zero_smul, turn_zero]
  | succ n ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, add_comm, turn_add]

private theorem rational_angles_dense : DenseRange (fun r : ℚ => angle r) := by
  have h : Function.Surjective angle := by
    intro t
    induction t using Angle.induction_on with
    | h a =>
      refine ⟨a / (2 * π), ?_⟩
      rw [angle, mul_div_cancel₀ _ (ne_of_gt two_pi_pos)]
  exact h.denseRange.comp Rat.denseRange_cast
    (Angle.continuous_coe.comp (continuous_const.mul continuous_id))

/-- Every turn admits arbitrarily close finite-order isometries with the
same axis. The error bound holds simultaneously at all points. -/
theorem periodic_turn_approx (i : Fin 2) (t : Angle) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : X → X) (q : ℕ), 0 < q ∧ Isometry S ∧
      (∀ x, S^[q] x = x) ∧ ∀ x, dist (turn i t x) (S x) < ε := by
  letI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  letI : CompactSpace Angle := inferInstanceAs (CompactSpace (AddCircle (2 * π)))
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (continuous_turn i)) ε hε
  obtain ⟨r, hr⟩ := rational_angles_dense.exists_dist_lt t hδ
  have hfin : IsOfFinAddOrder (angle r) := by
    apply (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div
      (a := 2 * π * (r : ℝ)) (p := 2 * π)).mpr
    exact ⟨r, (mul_div_cancel_left₀ _ (ne_of_gt two_pi_pos)).symm⟩
  refine ⟨turn i (angle r), addOrderOf (angle r), hfin.addOrderOf_pos, isometry r i, ?_, ?_⟩
  · intro x
    rw [iterate_turn, addOrderOf_nsmul_eq_zero, turn_zero]
  · intro x
    apply hclose (a := (t, x)) (b := (angle r, x))
    simpa only [Prod.dist_eq, dist_self, max_lt_iff] using And.intro hr hδ

#print axioms periodic_turn_approx

end FiniteApproximation.SphereRotation
