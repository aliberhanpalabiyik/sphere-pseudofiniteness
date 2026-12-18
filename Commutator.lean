import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Small elements of a bounded finite group commute

Choose a noncommuting partner nearest the identity. Its commutator with
the first element is even nearer, and so commutes with the first element.
This keeps every power of the commutator close to the identity.
Squaring a farthest power then shows that the commutator is trivial.
-/

namespace FiniteApproximation

variable {G E : Type*} [Group G] [NormedRing E]

private def commut (x y : G) : G := x * y * x⁻¹ * y⁻¹

private theorem commut_bound (A : G →* E) (hb : ∀ g, ‖A g‖ ≤ 3) (x y : G) :
    ‖A (commut x y) - 1‖ ≤ 18 * ‖A x - 1‖ * ‖A y - 1‖ := by
  let X := A x - 1
  let Y := A y - 1
  have hd : X * Y - Y * X = A (x * y) - A (y * x) := by
    rw [map_mul, map_mul]
    unfold X Y
    noncomm_ring
  have he : A (commut x y) - 1 =
      (X * Y - Y * X) * A x⁻¹ * A y⁻¹ := by
    rw [hd, sub_mul, sub_mul]
    simp only [← map_mul, commut, mul_assoc, mul_inv_cancel, mul_one, map_one]
  have hxy : ‖X * Y - Y * X‖ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  rw [he]
  calc
    _ ≤ ‖(X * Y - Y * X) * A x⁻¹‖ * ‖A y⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖X * Y - Y * X‖ * ‖A x⁻¹‖) * 3 :=
      mul_le_mul (norm_mul_le _ _) (hb _) (norm_nonneg _) (by positivity)
    _ ≤ ((‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖) * 3) * 3 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hxy (hb _) (norm_nonneg _) (by positivity)) (by norm_num)
    _ = _ := by unfold X Y; ring

private theorem commut_bound_right (A : G →* E) (hb : ∀ g, ‖A g‖ ≤ 3) (x y : G) :
    ‖A (commut x y) - 1‖ ≤ 30 * ‖A y - 1‖ := by
  let Y := A y - 1
  have he : A (commut x y) - 1 = (A x * Y * A x⁻¹ - Y) * A y⁻¹ := by
    have h : A x * Y * A x⁻¹ - Y = A (x * y * x⁻¹) - A y := by
      unfold Y
      rw [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel,
        map_one, sub_sub_sub_cancel_right]
    rw [h, sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hxy : ‖A x * Y * A x⁻¹‖ ≤ 3 * ‖Y‖ * 3 := by
    have h : ‖A x * Y‖ ≤ 3 * ‖Y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul h (hb _) (norm_nonneg _) (by positivity))
  rw [he]
  calc
    _ ≤ ‖A x * Y * A x⁻¹ - Y‖ * ‖A y⁻¹‖ := norm_mul_le _ _
    _ ≤ (3 * ‖Y‖ * 3 + ‖Y‖) * 3 :=
      mul_le_mul ((norm_sub_le _ _).trans (add_le_add_right hxy _))
        (hb _) (norm_nonneg _) (by positivity)
    _ = _ := by unfold Y; ring

private theorem commut_pow (A : G →* E) {x y : G}
    (hc : A (x * commut x y) = A (commut x y * x)) (n : ℕ) :
    A (commut x y ^ n) = A (commut (x ^ n) y) := by
  have h : Commute (A x) (A (commut x y)) := by
    rw [map_mul, map_mul] at hc
    exact hc
  induction n with
  | zero => simp [commut]
  | succ n ih =>
    have step : commut (x ^ (n + 1)) y = x * commut (x ^ n) y * x⁻¹ * commut x y := by
      unfold commut
      rw [pow_succ']
      group
    rw [step, pow_succ, map_mul, map_mul, map_mul, map_mul, ← ih, map_pow,
      (h.pow_right n).eq, mul_assoc _ (A x), ← map_mul, mul_inv_cancel, map_one, mul_one]

variable [Fintype G] [NormedSpace ℝ E]

private theorem small_powers (A : G →* E) (g : G)
    (h : ∀ n : ℕ, ‖A (g ^ n) - 1‖ < 1 / 2) : A g = 1 := by
  by_contra hne
  let S := Set.range fun n : ℕ => g ^ n
  obtain ⟨z, ⟨n, rfl⟩, hmax⟩ := Set.exists_max_image S (fun z => ‖A z - 1‖)
    (Set.toFinite _) ⟨_, 0, rfl⟩
  let u := A (g ^ n) - 1
  have hu : 0 < ‖u‖ :=
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le (hmax g ⟨1, pow_one _⟩)
  have hsmall : ‖u‖ < 1 / 2 := h n
  have he : u + u = (A (g ^ n * g ^ n) - 1) - u * u := by
    rw [map_mul]
    unfold u
    noncomm_ring
  have hdouble : ‖u + u‖ = 2 * ‖u‖ := by
    rw [← two_smul ℝ u, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hle : 2 * ‖u‖ ≤ ‖u‖ + ‖u‖ * ‖u‖ := by
    rw [← hdouble, he]
    exact (norm_sub_le _ _).trans (add_le_add (hmax _ ⟨n+n, pow_add _ _ _⟩) (norm_mul_le _ _))
  nlinarith

private theorem small_commute_aux (A : G →* E) (hb : ∀ g, ‖A g‖ ≤ 3)
    {x y : G} (hx : ‖A x - 1‖ < 1 / 100) (hy : ‖A y - 1‖ < 1 / 100) :
    A (x * y) = A (y * x) := by
  by_contra hne
  let S := {v : G | A (x * v) ≠ A (v * x)}
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image S (fun v => ‖A v - 1‖)
    (Set.toFinite _) ⟨y, hne⟩
  have hsmall := (hmin y hne).trans_lt hy
  have hvpos : 0 < ‖A v - 1‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro h
    exact hv (by simp [map_mul, h])
  have hc : A (x * commut x v) = A (commut x v * x) := by
    by_contra h
    have hle := (hmin (commut x v) h).trans (commut_bound A hb x v)
    nlinarith
  have h1 : A (commut x v) = 1 := by
    apply small_powers
    intro n
    rw [commut_pow A hc n]
    exact (commut_bound_right A hb (x ^ n) v).trans_lt (by linarith)
  apply hv
  have h := congrArg (fun z => z * A (v * x)) h1
  simpa only [one_mul, ← map_mul, commut, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one] using h

/-- In a uniformly bounded representation of a finite group, images within
one hundredth of the identity commute. -/
theorem small_commute [NormOneClass E] (A : G → E) (h1 : A 1 = 1)
    (hm : ∀ g h, A (g * h) = A g * A h) (hb : ∀ g, ‖A g‖ ≤ 3)
    {x y : G} (hx : ‖A x - 1‖ < 1 / 100) (hy : ‖A y - 1‖ < 1 / 100) :
    A (x * y) = A (y * x) :=
  small_commute_aux (G := G) (E := E) (x := x) (y := y)
    { toFun := A, map_one' := h1, map_mul' := hm } hb hx hy

#print axioms small_commute

end FiniteApproximation
