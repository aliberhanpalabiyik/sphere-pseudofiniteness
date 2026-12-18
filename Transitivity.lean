import FiniteActions
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.Pigeonhole

/-! A transitive limiting action cannot have all its small elements commute.
On a connected sphere that would force each such element to move every
point the same distance. -/
noncomputable section
namespace FiniteApproximation.Frame
open Chordal Function

variable {B : ℕ → Type} [∀ i, MetricSpace (B i)]
    {U : Ultrafilter ℕ} {π : ((i : ℕ) → B i) → Sphere}

def Small (u : Sphere → Sphere) := ∀ x, dist (u x) x < 1 / 1000

def Realized (π : ((i : ℕ) → B i) → Sphere) (u : Sphere → Sphere) :=
  Isometry u ∧ ∃ g : ∀ i, Sym (B i), Lifts π (fun i => (g i : B i → B i)) u

theorem transitive (P : Presents U π) (H : ∀ i, Homogeneous (B i)) (p x : Sphere) :
    ∃ u, Realized π u ∧ u p = x := by
  obtain ⟨a, ha⟩ := P.onto p
  obtain ⟨c, hc⟩ := P.onto x
  choose v hv hi he using fun i => H i (a i) (c i)
  let g : ∀ i, Sym (B i) := fun i => ⟨Equiv.ofBijective (v i) (hv i), hi i⟩
  obtain ⟨u, hu, hl⟩ := descend P g
  refine ⟨u, ⟨hu, g, hl⟩, ?_⟩
  rw [← ha, ← hl, ← hc]
  exact congrArg π (funext he)

theorem difference (P : Presents U π) {u v : Sphere → Sphere}
    (hu : Realized π u) (hv : Realized π v)
    (h : dist (extend u) (extend v) < 1 / 1000) :
    ∃ w, Realized π w ∧ Small w ∧ ∀ x, w (u x) = v x := by
  obtain ⟨hu, a, ha⟩ := hu
  obtain ⟨hv, b, hb⟩ := hv
  obtain ⟨w, hw, hl⟩ := descend P (fun i => b i * (a i)⁻¹)
  have he (x) : w (u x) = v x := by
    obtain ⟨c, rfl⟩ := P.onto x
    rw [← ha, ← hl, ← hb]
    apply congrArg π
    funext i
    change (b i * (a i)⁻¹) (a i (c i)) = b i (c i)
    simp
  refine ⟨w, ⟨hw, _, hl⟩, ?_, he⟩
  intro x
  obtain ⟨c, rfl⟩ := P.onto x
  let z := π (fun i => (a i)⁻¹ (c i))
  have hz : u z = π c := by
    unfold z
    rw [← ha]
    apply congrArg π
    funext i
    simp
  rw [← hz, he, dist_comm]
  change dist (u z : Space) (v z : Space) < _
  rw [dist_eq_norm, ← apply_sphere hu, ← apply_sphere hv, ← ContinuousLinearMap.sub_apply]
  rw [dist_eq_norm] at h
  have hh := (extend u - extend v).le_opNorm (z : Space)
  rw [norm_eq_of_mem_sphere] at hh
  linarith

theorem constant_of_finite [ConnectedSpace Sphere] {f : Sphere → ℝ}
    (hf : Continuous f) (hr : (Set.range f).Finite) (x y : Sphere) : f x = f y := by
  have le (a b) : f a ≤ f b := by
    by_contra! h
    exact (Set.Icc_infinite h) (hr.subset (intermediate_value_univ b a hf))
  exact le_antisymm (le x y) (le y x)

/-- A finite cover of the operator ball produces finitely many classes
of points. Two points in one class differ by a small limiting isometry.
For each small isometry the displacement is therefore constant on each
class. Connectedness then makes it constant everywhere. -/
theorem no_homogeneous [∀ i, Finite (B i)] [ConnectedSpace Sphere] [Infinite Sphere]
    (rigid : ∀ {u : Sphere → Sphere}, Isometry u → Small u →
      (∀ x y, dist (u x) x = dist (u y) y) → u = id)
    (P : Presents U π) (H : ∀ i, Homogeneous (B i)) : False := by
  classical
  choose v hv he using transitive P H (point 0)
  obtain ⟨T, _, hT, hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Op) 1) (show (0:ℝ) < 1 / 2000 by norm_num)
  letI : Finite T := hT
  have pick (x) : ∃ t : T, dist (extend (v x)) t.val < 1 / 2000 := by
    have hh : extend (v x) ∈ Metric.closedBall (0 : Op) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_extend (hv x).1
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hc hh)
    obtain ⟨ht', hdist⟩ := Set.mem_iUnion.mp ht
    exact ⟨⟨t, ht'⟩, hdist⟩
  choose k hk using pick
  have same {x y} (h : k x = k y) :
      ∃ w, Realized π w ∧ Small w ∧ w x = y := by
    have hh := dist_triangle (extend (v x)) (k x).val (extend (v y))
    rw [dist_comm (k x).val (extend (v y))] at hh
    have hy := hk y
    rw [← h] at hy
    obtain ⟨w, hw, hs, hxy⟩ := difference P (hv x) (hv y) (by linarith [hk x])
    refine ⟨w, hw, hs, ?_⟩
    simpa only [he] using hxy (point 0)
  obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite k
  obtain ⟨u, ⟨hu, a, ha⟩, su, heq⟩ := same hxy
  let f (z : Sphere) := dist (u z) z
  have const {z t} (h : k z = k t) : f z = f t := by
    obtain ⟨w, ⟨hw, b, hb⟩, sw, rfl⟩ := same h
    have hh : u (w z) = w (u z) := congrFun (commute P hu hw ha hb su sw) z
    unfold f
    rw [hh, hw.dist_eq]
  have hr : (Set.range f).Finite := by
    choose rep hrep using fun t : Set.range k => t.property
    refine (Set.finite_range (fun t => f (rep t))).subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨k z, z, rfl⟩, const (hrep ⟨k z, z, rfl⟩)⟩
  have hid := rigid hu su (constant_of_finite (hu.continuous.dist continuous_id) hr)
  rw [hid] at heq
  exact hne heq

#print axioms no_homogeneous

end FiniteApproximation.Frame
