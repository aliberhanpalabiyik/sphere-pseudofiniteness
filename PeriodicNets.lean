import Presentation

/-!
# Finite nets for a single periodic isometry

Close the prescribed centres under one period of the approximating rotation.
The finite spaces inherit their metric from the target, so the modulus holds
exactly even when the target rotation has infinite order.
-/

namespace FiniteApproximation

variable {X : Type} [MetricSpace X]

/-- Every finite family is contained in a finite union of complete orbits.
On this subset the original isometry restricts to an isometric permutation. -/
theorem finite_invariant_isometry {S : X → X} {q : ℕ} (hq : 0 < q)
    (hS : Isometry S) (hper : ∀ z, S^[q] z = z) {I : Type} [Finite I] (x : I → X) :
    ∃ (A : Set X) (F : A → A), A.Finite ∧ (∀ i, x i ∈ A) ∧
      Isometry F ∧ Function.Bijective F ∧ ∀ a : A, (F a).val = S a.val := by
  let A := Set.range fun p : I × Fin q => S^[p.2.val] (x p.1)
  have hfin : A.Finite := Set.finite_range _
  have hmem (i : I) : x i ∈ A := ⟨(i, ⟨0, hq⟩), rfl⟩
  have hclosed : Set.MapsTo S A A := by
    rintro _ ⟨⟨i, k⟩, rfl⟩
    change S (S^[k.val] (x i)) ∈ A
    rw [← Function.iterate_succ_apply' S k.val]
    rcases (Nat.succ_le_of_lt k.isLt).eq_or_lt with he | hl
    · rw [he, hper]
      exact hmem i
    · exact ⟨(i, ⟨_, hl⟩), rfl⟩
  let F : A → A := fun a => ⟨S a.val, hclosed a.property⟩
  have hF : Isometry F := isometry_iff_dist_eq.mpr fun a b => hS.dist_eq a.val b.val
  letI : Finite A := hfin
  exact ⟨A, F, hfin, hmem, hF, hF.injective.bijective_of_finite,
    fun _ => rfl⟩

/-- A uniform limit of periodic isometries satisfies the finite diagram
estimates in the signature with one unary function. -/
theorem netModels_of_periodic_approx {R : X → X} (hd : ∀ a b : X, dist a b ≤ 1)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ (S : X → X) (q : ℕ), 0 < q ∧ Isometry S ∧
      (∀ x, S^[q] x = x) ∧ ∀ x, dist (R x) (S x) < ε) :
    NetModels (fun _ : Unit => R) := by
  intro I _ _ x r hr _ hnet
  obtain ⟨S, q, hq, hS, hper, hclose⟩ := hp r hr
  obtain ⟨A, F, hfin, hmem, hF, _, hval⟩ := finite_invariant_isometry hq hS hper x
  let b : I → A := fun i => ⟨x i, hmem i⟩
  refine ⟨A, inferInstance, hfin.fintype, ⟨b (Classical.arbitrary I)⟩, fun _ => F, b,
    fun a c => hd a.val c.val, fun _ a c => (hF.dist_eq a c).le, ?_, ?_, ?_⟩
  · intro i l
    change |dist (x i) (x l) - dist (x i) (x l)| ≤ r
    rw [sub_self, abs_zero]
    exact hr.le
  · intro _ i l
    change |dist (F (b i)).val (x l) - dist (R (x i)) (x l)| ≤ r
    rw [hval, abs_sub_comm]
    exact (abs_dist_sub_le (R (x i)) (S (x i)) (x l)).trans (hclose _).le
  · intro a
    obtain ⟨i, hi⟩ := hnet a.val
    exact ⟨i, hi.le.trans (by linarith : r ≤ 2 * r)⟩

#print axioms netModels_of_periodic_approx

end FiniteApproximation
