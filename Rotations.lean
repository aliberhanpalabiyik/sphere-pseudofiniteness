import FiniteApproximation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# The two rotations

We use the radius-1/2 sphere in Euclidean three-space. Scaling the unit sphere
by 1/2 turns the normalized chordal metric into the ordinary ambient metric.
Index 0 acts about the x-axis, and index 1 acts about the z-axis.
-/

noncomputable section

open Real

namespace FiniteApproximation.SphereRotation

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev X := Metric.sphere (0 : E) (1 / 2)

/-- The angle of one turn multiplied by α. -/
def angle (α : ℝ) : Angle := ((2 * π * α : ℝ) : Angle)

/-- Right-handed rotations on the ambient space, in Cartesian coordinates. -/
def rotate (i : Fin 2) (t : Angle) (x : E) : E :=
  if i = 0 then
    !₂[x 0, t.cos * x 1 - t.sin * x 2, t.sin * x 1 + t.cos * x 2]
  else
    !₂[t.cos * x 0 - t.sin * x 1, t.sin * x 0 + t.cos * x 1, x 2]

theorem rotate_isometry (i : Fin 2) (t : Angle) : Isometry (rotate i t) := by
  refine isometry_iff_dist_eq.mpr fun x y => ?_
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  by_cases hi : i = 0 <;>
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, rotate, hi]
  · linear_combination ((x 1 - y 1)^2 + (x 2 - y 2)^2) * t.cos_sq_add_sin_sq
  · linear_combination ((x 0 - y 0)^2 + (x 1 - y 1)^2) * t.cos_sq_add_sin_sq

theorem rotate_origin (i : Fin 2) (t : Angle) : rotate i t 0 = 0 := by
  apply PiLp.ext
  intro j
  by_cases hi : i = 0 <;> fin_cases j <;> simp [rotate, hi]

/-- Restrict either rotation to the sphere. -/
def turn (i : Fin 2) (t : Angle) (x : X) : X :=
  ⟨rotate i t x.val, by
    apply Metric.mem_sphere.mpr
    rw [← rotate_origin i t, (rotate_isometry i t).dist_eq]
    exact Metric.mem_sphere.mp x.property⟩

/-- The two unary operations in the paper. -/
def R (α : ℝ) (s : Fin 2) : X → X := turn s (angle α)

theorem isometry (α : ℝ) (s : Fin 2) : Isometry (R α s) := by
  refine isometry_iff_dist_eq.mpr fun x y => ?_
  exact (rotate_isometry s (angle α)).dist_eq x.val y.val

def north : X :=
  ⟨!₂[(0 : ℝ), 0, 1 / 2], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(1 / 2 : ℝ)‖ ^ 2 = _
    norm_num⟩

theorem turn_zero (i : Fin 2) (x : X) : turn i 0 x = x := by
  apply Subtype.ext
  apply PiLp.ext
  intro j
  by_cases hi : i = 0 <;> fin_cases j <;> simp [turn, rotate, hi]

theorem turn_add (i : Fin 2) (s t : Angle) (x : X) :
    turn i (s + t) x = turn i s (turn i t x) := by
  apply Subtype.ext
  apply PiLp.ext
  intro j
  by_cases hi : i = 0 <;> fin_cases j <;>
    simp [turn, rotate, hi, Angle.sin_add, Angle.cos_add] <;> ring

theorem turn_word (α : ℝ) (i : Fin 2) (n : ℕ) :
    Word (R α) (turn i (n • angle α)) := by
  induction n with
  | zero =>
    rw [zero_smul, show turn i 0 = id from funext (turn_zero i)]
    exact .empty
  | succ n ih =>
    rw [succ_nsmul, add_comm, show turn i (angle α + n • angle α) =
      R α i ∘ turn i (n • angle α) from funext (turn_add i _ _)]
    exact .step i ih

/-- The forward multiples of an irrational angle are dense modulo 2π.
In a compact group the closures of nonnegative and integer multiples agree. -/
theorem angle_dense {α : ℝ} (h : Irrational α) :
    DenseRange fun n : ℕ => n • angle α := by
  letI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  letI : CompactSpace Angle := inferInstanceAs (CompactSpace (AddCircle (2 * π)))
  apply denseRange_zsmul_iff_nsmul.mp
  apply (AddCircle.denseRange_zsmul_coe_iff (a := 2 * π * α) (p := 2 * π)).mpr
  rwa [mul_div_cancel_left₀ _ (ne_of_gt Real.two_pi_pos)]

/-- The two circles sweep out the sphere, first choosing latitude and
then longitude. This map permits the two angles to vary independently. -/
def sweep (p : Angle × Angle) : X := turn 1 p.2 (turn 0 p.1 north)

theorem sweep_coords (p : Angle × Angle) :
    (sweep p).val =
      !₂[(1 / 2 : ℝ) * p.1.sin * p.2.sin,
         -((1 / 2 : ℝ) * p.1.sin * p.2.cos),
         (1 / 2 : ℝ) * p.1.cos] := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [sweep, turn, rotate, north] <;> ring

theorem continuous_sweep : Continuous sweep := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p => (sweep p).val)
  simp_rw [sweep_coords]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_const.mul (Angle.continuous_sin.comp continuous_fst)).mul
      (Angle.continuous_sin.comp continuous_snd)
  · exact ((continuous_const.mul (Angle.continuous_sin.comp continuous_fst)).mul
      (Angle.continuous_cos.comp continuous_snd)).neg
  · exact continuous_const.mul (Angle.continuous_cos.comp continuous_fst)

/-- Complex arguments give the two angles. The norm-times-trigonometric
identities hold even at zero, so the poles need no special treatment. -/
theorem surjective_sweep : Function.Surjective sweep := by
  intro x
  let u : ℂ := ⟨-x.val 1, x.val 0⟩
  let v : ℂ := ⟨x.val 2, ‖u‖⟩
  have hv : ‖v‖ = 1 / 2 := by
    have hx : ‖x.val‖ = 1 / 2 := by
      exact (dist_zero_right x.val).symm.trans (Metric.mem_sphere.mp x.property)
    rw [← hx, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
    change x.val 2 * x.val 2 + ‖u‖ * ‖u‖ = _
    rw [← sq ‖u‖, Complex.sq_norm, Complex.normSq_apply]
    simp only [u, Real.norm_eq_abs, sq_abs]
    ring
  have hs : (1 / 2 : ℝ) * sin v.arg = ‖u‖ := by rw [← hv, Complex.norm_mul_sin_arg]
  have hc : (1 / 2 : ℝ) * cos v.arg = x.val 2 := by rw [← hv, Complex.norm_mul_cos_arg]
  refine ⟨(v.arg, u.arg), Subtype.ext ?_⟩
  rw [sweep_coords]
  apply PiLp.ext
  intro j
  fin_cases j
  · change 1 / 2 * sin v.arg * sin u.arg = x.val 0
    rw [hs, Complex.norm_mul_sin_arg]
  · change -(1 / 2 * sin v.arg * cos u.arg) = x.val 1
    rw [hs, Complex.norm_mul_cos_arg]
    exact neg_neg _
  · exact hc

/-- Density of the forward orbit of the north pole. No inverses are needed. -/
theorem dense {α : ℝ} (h : Irrational α) :
    ∀ x : X, ∀ δ : ℝ, 0 < δ → ∃ w, Word (R α) w ∧ dist x (w north) < δ := by
  intro x δ hδ
  have hd := angle_dense h
  have hfull := surjective_sweep.denseRange.comp (hd.prodMap hd) continuous_sweep
  obtain ⟨⟨m, n⟩, hmn⟩ := hfull.exists_dist_lt x hδ
  exact ⟨_, (turn_word α 1 n).comp (turn_word α 0 m), hmn⟩

#print axioms isometry
#print axioms dense

end FiniteApproximation.SphereRotation
