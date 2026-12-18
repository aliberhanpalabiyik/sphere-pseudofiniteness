import Frame
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Topology.Separation.Connected
import Mathlib.LinearAlgebra.Determinant

/-!
# Constant displacement on the two-sphere

If an isometry moves every point the same distance, subtracting a scalar
multiple of the identity from its linear extension gives a skew-symmetric
operator. In dimension three this operator has a nonzero kernel. A small
displacement rules out the negative eigenvalue, so some point is fixed.
-/

noncomputable section
namespace FiniteApproximation.Frame
open Chordal
open scoped RealInnerProductSpace

theorem sphere_connected : ConnectedSpace Sphere := by
  have hr : 1 < Module.rank ℝ Space := Module.one_lt_rank_of_one_lt_finrank
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  exact isConnected_iff_connectedSpace.mp (isConnected_sphere hr 0 (by norm_num))

theorem sphere_infinite : Infinite Sphere := by
  letI : ConnectedSpace Sphere := sphere_connected
  let p := point 0
  have hp : p ≠ -p := by
    intro he
    have h := (antipode p p).mpr he
    rw [dist_self] at h
    exact not_le.mpr zero_lt_one h
  letI : Nontrivial Sphere := ⟨p, -p, hp⟩
  exact PreconnectedSpace.infinite

private theorem on_ray (x : Space) (hx : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ Sphere := by
  have hx' := norm_pos_iff.mpr hx
  let t : ℝ := (1 / 2) / ‖x‖
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
  exact div_mul_cancel₀ _ hx'.ne'

/-- In odd dimension a skew-symmetric matrix and its negative have
equal determinants, so both determinants vanish. -/
private theorem skew_kernel (T : Space →ₗ[ℝ] Space)
    (h : ∀ x : Sphere, ⟪T (x : Space), (x : Space)⟫ = 0) :
    ∃ x : Sphere, T (x : Space) = 0 := by
  have hz (x : Space) : ⟪T x, x⟫ = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨t, ht, hy⟩ := on_ray x hx
    have hh : ⟪T (t • x), t • x⟫ = 0 := h ⟨_, hy⟩
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht.ne')).resolve_left ht.ne'
  let M := LinearMap.toMatrix b.toBasis b.toBasis T
  have hM : M.transpose = -M := by
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    have hh := hz (b i + b j)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hz, hz,
      real_inner_comm (b j) (T (b i)), real_inner_comm (b i) (T (b j))] at hh
    linarith
  have hd : LinearMap.det T = 0 := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    change M.det = 0
    have hh := Matrix.det_transpose M
    rw [hM, Matrix.det_neg] at hh
    norm_num [J] at hh
    linarith
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
  obtain ⟨t, _, hy⟩ := on_ray x hne
  refine ⟨⟨t • x, hy⟩, ?_⟩
  change T (t • x) = 0
  rw [map_smul, LinearMap.mem_ker.mp hx, smul_zero]

theorem constant_displacement {u : Sphere → Sphere} (hu : Isometry u)
    (hs : ∀ x, dist (u x) x < 1 / 1000)
    (hc : ∀ x y, dist (u x) x = dist (u y) y) : u = id := by
  let p := point 0
  let c : ℝ := 1 - 2 * dist (u p) p ^ 2
  have hpos : 0 < c := by
    unfold c
    nlinarith [hs p, dist_nonneg (x := u p) (y := p)]
  let T : Space →ₗ[ℝ] Space := (extend u).toLinearMap - c • LinearMap.id
  have hT (x : Sphere) : T (x : Space) = (u x : Space) - c • (x : Space) := by
    change extend u (x : Space) - c • (x : Space) = _
    rw [apply_sphere hu]
  have hz (x : Sphere) : ⟪T (x : Space), (x : Space)⟫ = 0 := by
    rw [hT, inner_sub_left, real_inner_smul_left, inner_eq, inner_eq, dist_self, hc x p]
    unfold c
    ring
  obtain ⟨x, hx⟩ := skew_kernel T hz
  rw [hT] at hx
  have he := sub_eq_zero.mp hx
  have hn := congrArg norm he
  rw [norm_eq_of_mem_sphere, norm_smul, norm_eq_of_mem_sphere,
    Real.norm_of_nonneg hpos.le] at hn
  have hc1 : c = 1 := by linarith
  rw [hc1, one_smul] at he
  have hfix : u x = x := Subtype.ext he
  funext y
  exact dist_eq_zero.mp ((hc y x).trans (by rw [hfix, dist_self]))

#print axioms constant_displacement
#print axioms sphere_connected
#print axioms sphere_infinite

end FiniteApproximation.Frame
