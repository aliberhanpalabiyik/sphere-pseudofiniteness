import PeriodicNets
import PeriodicRotations
import RotationAxes
import Transfer
import Chordal

/-!
# The one-rotation remark

The symbol type is Unit. All finite structures must satisfy the same
nonexpansive modulus as in the two-symbol theorem. A choice of frame
allows an arbitrary axis, and the angle need not be irrational.
-/

namespace FiniteApproximation.SphereRotation
open Logic

/-- Uniform approximation by periodic isometries survives a change of frame. -/
private theorem periodic_inFrame_approx (e : X ≃ᵢ X) (t : Real.Angle) (ε : ℝ)
    (hε : 0 < ε) : ∃ (S : X → X) (q : ℕ), 0 < q ∧ Isometry S ∧
      (∀ x, S^[q] x = x) ∧ ∀ x, dist (inFrame e t x) (S x) < ε := by
  obtain ⟨S, q, hq, hS, hper, hclose⟩ := periodic_turn_approx 1 t ε hε
  let T : X → X := fun x => e (S (e.symm x))
  have he : Function.Semiconj e S T := fun x => by simp [T]
  refine ⟨T, q, hq, e.isometry.comp (hS.comp e.symm.isometry), ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← he.iterate_right q y, hper]
  · intro x
    unfold inFrame T
    rw [e.dist_eq]
    exact hclose _

/-- The closing remark, with the single rotation written in any isometric frame. -/
theorem one_rotation (e : X ≃ᵢ X) (t : Real.Angle) :
    Pseudofinite (fun _ : Unit => inFrame e t) := by
  letI : Nonempty X := Chordal.nonempty
  exact pseudofinite_of_netModels (fun _ a b => ((inFrame_isometry e t).dist_eq a b).le)
    (netModels_of_periodic_approx Chordal.diameter (periodic_inFrame_approx e t))

/-- The axis may pass through any prescribed point of the sphere. -/
theorem one_rotation_at (p : X) :
    ∃ e : X ≃ᵢ X, e north = p ∧ ∀ t : Real.Angle,
      inFrame e t p = p ∧ Pseudofinite (fun _ : Unit => inFrame e t) := by
  obtain ⟨e, rfl⟩ := frame_at p
  exact ⟨e, rfl, fun t => ⟨inFrame_fixes e t, one_rotation e t⟩⟩

/-- Keeping either one of the two named rotations gives a pseudofinite reduct. -/
theorem one_generator (α : ℝ) (i : Fin 2) :
    Pseudofinite (fun _ : Unit => R α i) := by
  letI : Nonempty X := Chordal.nonempty
  exact pseudofinite_of_netModels (fun _ a b => ((isometry α i).dist_eq a b).le)
    (netModels_of_periodic_approx Chordal.diameter (periodic_turn_approx i (angle α)))

/-- A single rotation preserves distance to its pole, so no forward orbit is dense. -/
theorem one_rotation_not_dense (e : X ≃ᵢ X) (t : Real.Angle) (x : X) :
    ¬ DenseRange (fun n : ℕ => (inFrame e t)^[n] x) := by
  intro hd
  let p := e north
  have hp : inFrame e t p = p := inFrame_fixes e t
  have h (y : X) : dist p y = dist p x := by
    refine hd.induction_on (p := fun z => dist p z = dist p x) y
      (isClosed_eq (continuous_const.dist continuous_id) continuous_const) ?_
    intro n
    change dist p ((inFrame e t)^[n] x) = dist p x
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', hp] using
        ((inFrame_isometry e t).dist_eq p ((inFrame e t)^[n] x)).trans ih
  have hfar := (Chordal.antipode p (-p)).mpr rfl
  rw [h (-p), ← h p, dist_self] at hfar
  exact one_pos.not_ge hfar

#print axioms one_rotation_not_dense
#print axioms one_rotation
#print axioms one_rotation_at
#print axioms one_generator

end FiniteApproximation.SphereRotation
