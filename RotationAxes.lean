import Rotations

/-! Rotations about arbitrary axes, expressed by changing the frame of the
standard rotation about the z-axis. -/

noncomputable section
namespace FiniteApproximation.SphereRotation

private def turnEquiv (i : Fin 2) (t : Real.Angle) : X ≃ᵢ X :=
  IsometryEquiv.mk' (turn i t) (turn i (-t))
    (fun x => by rw [← turn_add, add_neg_cancel, turn_zero])
    (isometry_iff_dist_eq.mpr fun x y => (rotate_isometry i t).dist_eq x.val y.val)

/-- Every point of the sphere can serve as the pole of a rotation. -/
theorem frame_at (p : X) : ∃ e : X ≃ᵢ X, e north = p := by
  obtain ⟨⟨s, t⟩, h⟩ := surjective_sweep p
  exact ⟨(turnEquiv 0 s).trans (turnEquiv 1 t), h⟩

/-- Conjugate the z-axis rotation by a change of frame. -/
def inFrame (e : X ≃ᵢ X) (t : Real.Angle) : X → X :=
  fun x => e (turn 1 t (e.symm x))

theorem inFrame_isometry (e : X ≃ᵢ X) (t : Real.Angle) : Isometry (inFrame e t) :=
  e.isometry.comp ((turnEquiv 1 t).isometry.comp e.symm.isometry)

theorem inFrame_fixes (e : X ≃ᵢ X) (t : Real.Angle) : inFrame e t (e north) = e north := by
  rw [inFrame, e.symm_apply_apply]
  apply congrArg e
  apply Subtype.ext
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [turn, rotate, north]

#print axioms frame_at
#print axioms inFrame_isometry
#print axioms inFrame_fixes

end FiniteApproximation.SphereRotation
