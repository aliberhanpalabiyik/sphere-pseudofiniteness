import FiniteApproximation

/-!
The finite net estimates and metric presentation of Lemma 1.
The hypothesis `NetModels` is discharged by the logical argument separately.
-/

open Filter Function
open scoped Topology
namespace FiniteApproximation

variable {X : Type} [MetricSpace X]

/-- Realizations of the three simultaneous estimates of Lemma 1.
The index type need not be a subset of the target or of a finite model. -/
def NetModels (R : Fin 2 → X → X) : Prop :=
  ∀ (I : Type) [Finite I] [Nonempty I] (x : I → X) (r : ℝ), 0 < r → r ≤ 1 →
    (∀ z : X, ∃ i, dist z (x i) < r) →
    ∃ (A : Type) (_d : MetricSpace A) (_fin : Fintype A) (_ne : Nonempty A)
      (G : Fin 2 → A → A) (b : I → A),
      (∀ a c : A, dist a c ≤ 1) ∧ (∀ s, Short (G s)) ∧
      (∀ i l, |dist (b i) (b l) - dist (x i) (x l)| ≤ r) ∧
      (∀ s i l, |dist (G s (b i)) (b l) - dist (R s (x i)) (x l)| ≤ r) ∧
      ∀ a : A, ∃ i, dist a (b i) ≤ 2*r

variable [CompactSpace X] [Nonempty X] {R : Fin 2 → X → X}

/-- Choose centres in one finite model. Distinct indices may label the
same point. The three conclusions on q are the 5r, 4r and 5r estimates. -/
theorem NetModels.stage (hp : NetModels R) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ (A : Type) (_d : MetricSpace A) (_fin : Fintype A) (_ne : Nonempty A)
      (G : Fin 2 → A → A) (q : A → X),
      (∀ a c : A, dist a c ≤ 1) ∧ (∀ s, Short (G s)) ∧
      (∀ a c, |dist (q a) (q c) - dist a c| ≤ 5*r) ∧
      (∀ z : X, ∃ a : A, dist (q a) z ≤ 4*r) ∧
      ∀ s a, dist (R s (q a)) (q (G s a)) ≤ 5*r := by
  classical
  obtain ⟨I, _, hI, hc⟩ :=
    finite_cover_balls_of_compact (X := X) isCompact_univ hr
  letI : Finite I := hI
  have hnet : ∀ z : X, ∃ i : I, dist z i.val < r := by
    intro z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc (Set.mem_univ z))
    obtain ⟨h, hd⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i, h⟩, hd⟩
  letI : Nonempty I := ⟨(hnet (Classical.arbitrary X)).choose⟩
  obtain ⟨A, d, fin, ne, G, b, hdiam, hG, hpairs, hmaps, hcover⟩ :=
    hp I Subtype.val r hr hr' hnet
  choose p hnear using hcover
  let q : A → X := fun a => (p a).val
  refine ⟨A, d, fin, ne, G, q, hdiam, hG, ?_, ?_, ?_⟩
  · intro a c
    have h := abs_le.mp (hpairs (p a) (p c))
    dsimp only [q]
    exact abs_le.mpr ⟨by linarith [h.2, hnear a, hnear c,
      dist_triangle4_right a c (b (p a)) (b (p c))],
      by linarith [h.1, hnear a, hnear c, dist_triangle4_left a c (b (p a)) (b (p c))]⟩
  · intro z
    obtain ⟨i, hi⟩ := hnet z
    refine ⟨b i, ?_⟩
    have h := (abs_le.mp (hpairs i (p (b i)))).1
    rw [dist_comm]
    dsimp only [q]
    linarith [hnear (b i), dist_triangle z i.val (p (b i)).val]
  · intro s a
    have h := (abs_le.mp (hmaps s (p a) (p (G s a)))).1
    dsimp only [q]
    linarith [hnear a, hnear (G s a), hG s a (b (p a)),
      dist_triangle_left (G s (b (p a))) (b (p (G s a))) (G s a)]

/-- The metric presentation in Lemma 1. We index from zero, so the mesh
is 1/(n+1). The ultrafilter refines the cofinite filter on ℕ and is
therefore nonprincipal. -/
theorem presentation (hR : ∀ s, Short (R s)) (hp : NetModels R) :
    ∃ (A : ℕ → Type) (_d : ∀ i, MetricSpace (A i))
      (_fin : ∀ i, Fintype (A i)) (_ne : ∀ i, Nonempty (A i))
      (U : Ultrafilter ℕ) (π : ((i : ℕ) → A i) → X) (G : ∀ i, Fin 2 → A i → A i),
      (↑U : Filter ℕ) ≤ atTop ∧ (∀ i (a c : A i), dist a c ≤ 1) ∧
      Presents U π ∧ (∀ i s, Short (G i s)) ∧
      ∀ s, Lifts π (fun i => G i s) (R s) := by
  classical
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by
    dsimp only [r]
    exact one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr' (n : ℕ) : r n ≤ 1 := by
    dsimp only [r]
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose A d fin ne G q hdiam hG hdist hdense hmap using
    fun n => hp.stage (r n) (hr n) (hr' n)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hlim : Tendsto r (↑U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu
  have hz (c : ℝ) : Tendsto (fun n => c * r n) (↑U : Filter ℕ) (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul c
  let π := fun a : ∀ i, A i => (U.map (fun n => q n (a n))).lim
  have hπ (a : ∀ i, A i) :
      Tendsto (fun n => q n (a n)) (↑U : Filter ℕ) (𝓝 (π a)) :=
    (U.map (fun n => q n (a n))).le_nhds_lim
  refine ⟨A, d, fin, ne, U, π, G, hu, hdiam, ⟨?_, ?_⟩, hG, ?_⟩
  · intro z
    choose a ha using fun n => hdense n z
    refine ⟨a, tendsto_nhds_unique (hπ a) ?_⟩
    exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_const_nhds.squeeze (hz 4) (fun _ => dist_nonneg) ha)
  · intro a b
    apply ((hπ a).dist (hπ b)).congr_dist
    refine tendsto_const_nhds.squeeze (hz 5) (fun _ => dist_nonneg) ?_
    intro n
    simpa only [Real.dist_eq] using hdist n (a n) (b n)
  · intro s a
    have hc : Continuous (R s) :=
      Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => (hR s y x).trans_lt hy⟩
    refine tendsto_nhds_unique (hπ (fun n => G n s (a n))) ?_
    apply ((hc.tendsto (π a)).comp (hπ a)).congr_dist
    exact tendsto_const_nhds.squeeze (hz 5) (fun _ => dist_nonneg) (fun n => hmap n s (a n))

#print axioms NetModels.stage
#print axioms presentation

end FiniteApproximation
