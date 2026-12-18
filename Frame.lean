import Chordal

/-! Extension of sphere isometries to three-dimensional linear maps.
Distances to the three coordinate points determine a vector on the sphere.
This provides concrete matrices for the finite actions in the supplement. -/
noncomputable section
namespace FiniteApproximation.Frame
open Chordal Filter
open scoped RealInnerProductSpace Topology

abbrev Op := Space →L[ℝ] Space
abbrev J := Fin 3
def b := EuclideanSpace.basisFun J ℝ

def point (i : J) : Sphere :=
  ⟨(1 / 2 : ℝ) • b i, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, b.norm_eq_one, Real.norm_eq_abs]
    norm_num⟩

theorem inner_eq (x y : Sphere) :
    ⟪(x : Space), (y : Space)⟫ = (1/4 - dist x y ^ 2 / 2 : ℝ) := by
  change _ = 1/4 - dist (x : Space) (y : Space) ^ 2 / 2
  rw [dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  ring

def matrix (v : J → Space) : Op :=
  ∑ i, (innerSL ℝ (b i)).smulRight (v i)

theorem matrix_apply (v : J → Space) (x : Space) :
    matrix v x = ∑ i, ⟪b i, x⟫ • v i := by
  simp [matrix, ContinuousLinearMap.sum_apply]

theorem expand (x : Space) : (∑ i, ⟪b i, x⟫ • b i) = x := by
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x

def extend (u : Sphere → Sphere) : Op :=
  matrix (fun i => (2 : ℝ) • (u (point i) : Space))

theorem apply_sphere {u : Sphere → Sphere} (hu : Isometry u) (x : Sphere) :
    extend u (x : Space) = (u x : Space) := by
  have hp (i : J) (y : Sphere) :
      ⟪(2 : ℝ) • (u (point i) : Space), (u y : Space)⟫ = ⟪b i, (y : Space)⟫ := by
    rw [real_inner_smul_left, inner_eq, hu.dist_eq, ← inner_eq]
    change 2 * ⟪(1/2 : ℝ) • b i, (y : Space)⟫ = _
    rw [real_inner_smul_left]
    ring
  have hh (y : Sphere) : ⟪extend u (x : Space), (u y : Space)⟫ = ⟪(x : Space), (y : Space)⟫ := by
    calc
      _ = ⟪∑ i, ⟪b i, (x : Space)⟫ • b i, (y : Space)⟫ := by
        simp only [extend, matrix_apply, sum_inner, real_inner_smul_left, hp]
      _ = _ := by rw [expand]
  have hn : ⟪extend u (x : Space), extend u (x : Space)⟫ = ⟪(x : Space), (x : Space)⟫ := by
    calc
      _ = ⟪(x : Space), ∑ i, ⟪b i, (x : Space)⟫ • b i⟫ := by
        conv_lhs => rhs; rw [extend, matrix_apply]
        simp only [inner_sum, real_inner_smul_right, hh]
        apply Finset.sum_congr rfl
        intro i _
        change _ * (2 * ⟪(x : Space), (1/2 : ℝ) • b i⟫) = _
        rw [real_inner_smul_right]
        ring
      _ = _ := by rw [expand]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hn
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hz : ‖extend u (x : Space) - (u x : Space)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hh, hn, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
      norm_eq_of_mem_sphere]
    ring
  exact sq_eq_zero_iff.mp hz

theorem bound {M : Op} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : Sphere, ‖M x‖ ≤ c / 2) :
    ‖M‖ ≤ c := by
  apply M.opNorm_le_bound hc
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let t : ℝ := (1/2) / ‖x‖
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * ‖x‖ = 1/2 := div_mul_cancel₀ _ hx'.ne'
  have hy : t • x ∈ Metric.sphere (0 : Space) (1/2) := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ht']
  have hh : ‖M (t • x)‖ ≤ c / 2 := h ⟨_, hy⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hh
  apply le_of_mul_le_mul_left _ ht
  rw [mul_left_comm, ht']
  linarith

theorem norm_extend {u : Sphere → Sphere} (hu : Isometry u) : ‖extend u‖ ≤ 1 := by
  apply bound zero_le_one
  intro x
  rw [apply_sphere hu, norm_eq_of_mem_sphere]

theorem near {u : Sphere → Sphere} (hu : Isometry u)
    (hs : ∀ x, dist (u x) x < 1 / 1000) : ‖extend u - 1‖ ≤ 1 / 500 := by
  apply bound (by norm_num)
  intro x
  rw [ContinuousLinearMap.sub_apply, apply_sphere hu, ContinuousLinearMap.one_apply]
  have hh : dist (u x : Space) (x : Space) < 1 / 1000 := hs x
  rw [dist_eq_norm] at hh
  linarith

theorem ext_sphere {M N : Op} (h : ∀ x : Sphere, M x = N x) : M = N := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply bound le_rfl
  intro x
  simp [h x]

theorem prod {u v : Sphere → Sphere} (hu : Isometry u) (hv : Isometry v) :
    extend (u ∘ v) = extend u * extend v := by
  apply ext_sphere
  intro x
  rw [apply_sphere (hu.comp hv), ContinuousLinearMap.mul_apply, apply_sphere hv, apply_sphere hu]
  rfl

theorem tendsto_matrix {l : Filter ℕ} {v : ℕ → J → Space} {w : J → Space}
    (hv : ∀ i, Tendsto (fun n => v n i) l (𝓝 (w i))) :
    Tendsto (fun n => matrix (v n)) l (𝓝 (matrix w)) := by
  unfold matrix
  apply tendsto_finset_sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ Space Space (innerSL ℝ (b i))).continuous.tendsto
    (w i)).comp (hv i)

#print axioms apply_sphere
#print axioms norm_extend
#print axioms prod

end FiniteApproximation.Frame
