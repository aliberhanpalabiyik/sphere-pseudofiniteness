import Main
import OneRotation
import Mathlib.RingTheory.Real.Irrational

/-! A closed instance, and regression checks for the axiom lists.
The default Lake build includes these checks. -/
namespace FiniteApproximation.SphereRotation
open Logic

theorem concrete :
    let α := Real.sqrt 2 - 1
    0 < α ∧ α < 1 ∧ Irrational α ∧ Pseudocompact (R α) ∧ ¬ Pseudofinite (R α) := by
  have h : Irrational (Real.sqrt 2 - 1) := by
    simpa using irrational_sqrt_two.sub_ratCast (1 : ℚ)
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith, h, counterexample h⟩

/-- info: 'FiniteApproximation.SphereRotation.gelander_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gelander_sphere

/-- info: 'FiniteApproximation.SphereRotation.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counterexample

/-- info: 'FiniteApproximation.SphereRotation.concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concrete

/-- info: 'FiniteApproximation.SphereRotation.one_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_rotation

/-- info: 'FiniteApproximation.SphereRotation.one_rotation_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_rotation_at

/-- info: 'FiniteApproximation.SphereRotation.one_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_generator

/-- info: 'FiniteApproximation.SphereRotation.one_rotation_not_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_rotation_not_dense

#check counterexample
#check concrete
#check one_rotation
#check one_rotation_at
#check one_generator
#check one_rotation_not_dense
#print axioms concrete
#print axioms one_rotation

end FiniteApproximation.SphereRotation
