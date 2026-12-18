import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Correcting a finite approximate representation

Minimize the distance to the initial map plus eight times the multiplicative
defect. Averaging the defect against the original approximate inverses halves
it at a smaller cost, so a minimizer is multiplicative.
-/

noncomputable section

open scoped BigOperators

namespace FiniteApproximation

abbrev EndE := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)

section Average

variable {G : Type} [Fintype G]

private def avg (f : G → EndE) : EndE :=
  (Fintype.card G : ℝ)⁻¹ • ∑ x, f x

private theorem avg_bound [Nonempty G] {f : G → EndE} {r : ℝ} (h : ∀ x, ‖f x‖ ≤ r) :
    ‖avg f‖ ≤ r := by
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => r)
    (fun x _ => h x)).trans (by simp))

private theorem avg_const [Nonempty G] (a : EndE) : avg (fun _ : G => a) = a := by
  rw [avg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity)]

private theorem avg_add (f g : G → EndE) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, smul_add]

private theorem avg_sub (f g : G → EndE) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, smul_sub]

private theorem avg_mul (f : G → EndE) (a : EndE) :
    avg (fun x => f x * a) = avg f * a := by
  rw [avg, avg, ← Finset.sum_mul]
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]

private theorem mul_avg (f : G → EndE) (a : EndE) :
    avg (fun x => a * f x) = a * avg f := by
  rw [avg, avg, ← Finset.mul_sum]
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, map_smul]

end Average

variable {G : Type} [Group G] [Fintype G]

private def defect (A : G → EndE) (p : G × G) := A (p.1 * p.2) - A p.1 * A p.2

private theorem defect_le (A : G → EndE) (g h : G) :
    ‖A (g * h) - A g * A h‖ ≤ ‖defect A‖ := norm_le_pi_norm (defect A) (g, h)

omit [Fintype G] in
private theorem continuous_defect : Continuous (defect (G := G)) := by
  apply continuous_pi
  intro p
  exact (continuous_apply _).sub ((continuous_apply _).mul (continuous_apply _))

private def correction (Q A : G → EndE) (g : G) : EndE :=
  avg (fun x => defect A (g, x) * Q x⁻¹)

private theorem correction_le {Q : G → EndE} (A : G → EndE) (hb : ∀ g, ‖Q g‖ ≤ 2) (g : G) :
    ‖correction Q A g‖ ≤ 2 * ‖defect A‖ := by
  apply avg_bound
  intro x
  rw [mul_comm (2 : ℝ)]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (defect_le A g x) (hb _) (norm_nonneg _) (norm_nonneg _))

/-- Associativity cancels the leading terms in the defect of the corrected map. -/
private theorem correction_identity (Q A : G → EndE) (g h : G) :
    defect (A + correction Q A) (g,h) =
      avg (fun x => (defect A (g,h) * (1 - A x * Q x⁻¹) +
        defect A (g,h*x) * (Q x⁻¹ - Q (h*x)⁻¹ * A h))) -
      correction Q A g * correction Q A h := by
  have shift : correction Q A g = avg (fun x => defect A (g, h*x) * Q (h*x)⁻¹) := by
    unfold correction avg
    congr 1
    exact (Fintype.sum_equiv (Equiv.mulLeft h) (fun x => defect A (g,h*x) * Q (h*x)⁻¹)
      (fun x => defect A (g,x) * Q x⁻¹) (fun x => rfl)).symm
  have aux (x : G) :
      defect A (g,h) * (1 - A x * Q x⁻¹) +
        defect A (g,h*x) * (Q x⁻¹ - Q (h*x)⁻¹ * A h) =
      defect A (g,h) + defect A (g*h,x) * Q x⁻¹ -
        A g * (defect A (h,x) * Q x⁻¹) - (defect A (g,h*x) * Q (h*x)⁻¹) * A h := by
    simp only [defect, mul_assoc, sub_mul, mul_sub, mul_one]
    abel
  simp_rw [aux]
  rw [avg_sub, avg_sub, avg_add, avg_const, mul_avg, avg_mul, ← shift]
  change A (g*h) + correction Q A (g*h) -
    (A g + correction Q A g) * (A h + correction Q A h) =
    A (g*h) - A g * A h + correction Q A (g*h) - A g * correction Q A h -
      correction Q A g * A h - correction Q A g * correction Q A h
  simp only [add_mul, mul_add]
  abel

private theorem correction_defect {Q A : G → EndE} {d : ℝ} (hd' : d < 1 / 1000)
    (h1 : Q 1 = 1) (hb : ∀ g, ‖Q g‖ ≤ 2)
    (hm : ∀ g h, ‖Q (g*h) - Q g * Q h‖ ≤ d)
    (ha : ‖A - Q‖ ≤ 8*d) (he : ‖defect A‖ ≤ d) :
    ‖defect (A + correction Q A)‖ ≤ ‖defect A‖ / 2 := by
  have ha' (x : G) : ‖A x - Q x‖ ≤ 8*d := (norm_le_pi_norm (A - Q) x).trans ha
  have left (x : G) : ‖1 - A x * Q x⁻¹‖ ≤ 17*d := by
    have hu : ‖1 - Q x * Q x⁻¹‖ ≤ d := by simpa [h1] using hm x x⁻¹
    rw [show (1 : EndE) - A x * Q x⁻¹ =
        (1 - Q x * Q x⁻¹) - (A x - Q x) * Q x⁻¹ by rw [sub_mul]; abel]
    refine (norm_sub_le _ _).trans ((add_le_add hu ((norm_mul_le _ _).trans
      (mul_le_mul (ha' x) (hb _) (norm_nonneg _) (by linarith [norm_nonneg (defect A)])))).trans ?_)
    linarith
  have right (h x : G) : ‖Q x⁻¹ - Q (h*x)⁻¹ * A h‖ ≤ 17*d := by
    have hu : ‖Q x⁻¹ - Q (h*x)⁻¹ * Q h‖ ≤ d := by simpa [mul_assoc] using hm (h*x)⁻¹ h
    rw [show Q x⁻¹ - Q (h*x)⁻¹ * A h =
        (Q x⁻¹ - Q (h*x)⁻¹ * Q h) - Q (h*x)⁻¹ * (A h - Q h)
        by rw [mul_sub]; abel]
    refine (norm_sub_le _ _).trans ((add_le_add hu ((norm_mul_le _ _).trans
      (mul_le_mul (hb _) (ha' h) (norm_nonneg _) (by norm_num)))).trans ?_)
    linarith
  apply (pi_norm_le_iff_of_nonempty _).mpr
  rintro ⟨g,h⟩
  rw [correction_identity]
  refine (norm_sub_le _ _).trans ?_
  refine le_trans (b := 2 * (‖defect A‖ * (17*d)) + (2 * ‖defect A‖) * (2 * ‖defect A‖))
    (add_le_add ?_ ((norm_mul_le _ _).trans (mul_le_mul (correction_le A hb g)
      (correction_le A hb h) (norm_nonneg _) (by positivity)))) ?_
  · apply avg_bound
    intro x
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul (defect_le A g h) (left x)
        (norm_nonneg _) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul (defect_le A g (h*x)) (right h x)
        (norm_nonneg _) (norm_nonneg _))))
  · nlinarith [norm_nonneg (defect A), mul_le_mul_of_nonneg_right he (norm_nonneg (defect A)),
      mul_le_mul_of_nonneg_right hd'.le (norm_nonneg (defect A))]

/-- A sufficiently good approximate representation of a finite group lies
uniformly close to a representation on the same three-dimensional space. -/
theorem stability {Q : G → EndE} {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 1000)
    (h1 : Q 1 = 1) (hb : ∀ g, ‖Q g‖ ≤ 2)
    (hm : ∀ g h, ‖Q (g*h) - Q g * Q h‖ ≤ d) :
    ∃ A : G → EndE, A 1 = 1 ∧ (∀ g h, A (g*h) = A g * A h) ∧ (∀ g, ‖A g - Q g‖ ≤ 8*d) := by
  let cost := fun A : G → EndE => ‖A - Q‖ + 8 * ‖defect A‖
  have hc : Continuous cost :=
    (continuous_id.sub continuous_const).norm.add (continuous_const.mul continuous_defect.norm)
  have hQ : Q ∈ Metric.closedBall Q (8*d) := Metric.mem_closedBall_self (by positivity)
  obtain ⟨A, hA, hmin⟩ :=
    (isCompact_closedBall Q (8*d)).exists_isMinOn ⟨Q, hQ⟩ hc.continuousOn
  have hcA : ‖A - Q‖ + 8 * ‖defect A‖ ≤ 8*d := by
    refine (hmin hQ).trans ?_
    have hQd : ‖defect Q‖ ≤ d := (pi_norm_le_iff_of_nonempty _).mpr fun p => hm p.1 p.2
    simpa [cost] using mul_le_mul_of_nonneg_left hQd (by norm_num : (0 : ℝ) ≤ 8)
  have ha : ‖A - Q‖ ≤ 8*d := by rwa [Metric.mem_closedBall, dist_eq_norm] at hA
  have he : ‖defect A‖ ≤ d := by linarith [norm_nonneg (A - Q)]
  have he' := correction_defect hd' h1 hb hm ha he
  have hB : ‖correction Q A‖ ≤ 2 * ‖defect A‖ :=
    (pi_norm_le_iff_of_nonempty _).mpr (correction_le A hb)
  have hdist : ‖A + correction Q A - Q‖ ≤ ‖A - Q‖ + 2 * ‖defect A‖ := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hB)
  have hmem : A + correction Q A ∈ Metric.closedBall Q (8*d) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_nonneg (defect A)]
  have hz : ‖defect A‖ ≤ 0 := by
    have h : cost A ≤ cost (A + correction Q A) := hmin hmem
    unfold cost at h
    linarith
  have hmul (g h : G) : A (g*h) = A g * A h :=
    sub_eq_zero.mp (norm_le_zero_iff.mp ((defect_le A g h).trans hz))
  have hclose (g : G) : ‖A g - Q g‖ ≤ 8*d := (norm_le_pi_norm (A - Q) g).trans ha
  refine ⟨A, ?_, hmul, hclose⟩
  have hone : ‖1 - A 1‖ < 1 := by
    have h := hclose 1
    rw [h1, norm_sub_rev] at h
    linarith
  have hsq : (1 - A 1) * (1 - A 1) = 1 - A 1 := by
    have hid : A 1 * A 1 = A 1 := by simpa using (hmul 1 1).symm
    rw [sub_mul, one_mul, mul_sub, mul_one, hid, sub_self, sub_zero]
  have hnorm := norm_mul_le (1 - A 1) (1 - A 1)
  rw [hsq] at hnorm
  by_contra hn
  have hp : 0 < ‖1 - A 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  nlinarith

#print axioms stability

end FiniteApproximation
