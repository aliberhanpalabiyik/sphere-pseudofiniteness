import Chordal

/-!
Realize a Gromov–Hausdorff limit by representatives. A nearest point in
the sphere in an optimal common embedding gives a map with distortion
and covering radius at most twice the Gromov–Hausdorff distance.
-/

open Chordal GromovHausdorff Filter
open scoped Topology
namespace FiniteApproximation

local instance : Nonempty Sphere := Chordal.nonempty

private theorem nearest {A B Z : Type} [MetricSpace A] [MetricSpace B] [MetricSpace Z]
    [Nonempty A] [CompactSpace A] [Nonempty B] [CompactSpace B]
    {f : A → Z} {g : B → Z} (hf : Isometry f) (hg : Isometry g) (a : A) :
    ∃ b, dist (f a) (g b) ≤ Metric.hausdorffDist (Set.range f) (Set.range g) := by
  have cf := isCompact_range hf.continuous
  have cg := isCompact_range hg.continuous
  have fin := Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded
    (Set.range_nonempty f) (Set.range_nonempty g) cf.isBounded cg.isBounded
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := cg.exists_infDist_eq_dist (Set.range_nonempty g) (f a)
  exact ⟨b, hb.ge.trans (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self a) fin)⟩

private theorem gh_approx (Y : Type) [MetricSpace Y] [Finite Y] [Nonempty Y] :
    ∃ q : Y → Sphere,
      (∀ a b, |dist (q a) (q b) - dist a b| ≤ 2 * ghDist Sphere Y) ∧
      ∀ z : Sphere, ∃ a : Y, dist (q a) z ≤ 2 * ghDist Sphere Y := by
  obtain ⟨f, g, hf, hg, hd⟩ := ghDist_eq_hausdorffDist Sphere Y
  choose q hq using nearest hg hf
  rw [hd, Metric.hausdorffDist_comm]
  refine ⟨q, ?_, ?_⟩
  · intro a b
    rw [← hf.dist_eq, ← hg.dist_eq]
    exact abs_le.mpr ⟨by linarith [hq a, hq b,
      dist_triangle4_right (g a) (g b) (f (q a)) (f (q b))],
      by linarith [hq a, hq b, dist_triangle4_left (g a) (g b) (f (q a)) (f (q b))]⟩
  · intro z
    obtain ⟨a, ha⟩ := nearest hf hg z
    rw [Metric.hausdorffDist_comm] at ha
    refine ⟨a, ?_⟩
    rw [← hf.dist_eq, dist_comm]
    linarith [hq a, dist_triangle (f z) (g a) (f (q a))]

/-- For a sequence of finite spaces converging to the sphere, the limiting
distances and every point of the sphere are realized along one ultrafilter. -/
theorem gh_presents {Y : ℕ → Type} [∀ i, MetricSpace (Y i)] [∀ i, Finite (Y i)]
    [∀ i, Nonempty (Y i)] (h : Tendsto (fun i => ghDist Sphere (Y i)) atTop (𝓝 0)) :
    ∃ (U : Ultrafilter ℕ) (π : ((i : ℕ) → Y i) → Sphere), Presents U π := by
  classical
  choose q hpairs hcover using fun i => gh_approx (Y i)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hz : Tendsto (fun i => 2 * ghDist Sphere (Y i)) (↑U : Filter ℕ) (𝓝 0) := by
    simpa only [mul_zero] using (h.mono_left hu).const_mul 2
  let π := fun a : ∀ i, Y i => (U.map (fun i => q i (a i))).lim
  have hπ (a : ∀ i, Y i) :
      Tendsto (fun i => q i (a i)) (↑U : Filter ℕ) (𝓝 (π a)) :=
    (U.map (fun i => q i (a i))).le_nhds_lim
  refine ⟨U, π, ⟨?_, ?_⟩⟩
  · intro z
    choose a ha using fun i => hcover i z
    refine ⟨a, tendsto_nhds_unique (hπ a) ?_⟩
    exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_const_nhds.squeeze hz (fun _ => dist_nonneg) ha)
  · intro a b
    apply ((hπ a).dist (hπ b)).congr_dist
    refine tendsto_const_nhds.squeeze hz (fun _ => dist_nonneg) ?_
    intro i
    simpa only [Real.dist_eq] using hpairs i (a i) (b i)

#print axioms gh_presents

end FiniteApproximation
