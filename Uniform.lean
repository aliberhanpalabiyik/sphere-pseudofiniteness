import FiniteApproximation

/-!
Lemma 3 of the article. The words are transformations of finite spaces.
Their lengths need not be bounded, even along the ultrafilter.
-/

open Filter Function
open scoped Topology
namespace FiniteApproximation

variable {X : Type*} [MetricSpace X]

/-- On the limiting space we use the supremum of all distance losses.
For induced maps the supremum is attained, as proved below. -/
noncomputable def distortion (F : X → X) : ℝ :=
  sSup (Set.range fun p : X × X => dist p.1 p.2 - dist (F p.1) (F p.2))

theorem HasLoss.distortion_eq {F : X → X} {t : ℝ} (h : HasLoss F t) :
    distortion F = t := by
  obtain ⟨x, y, he⟩ := h.2
  apply IsGreatest.csSup_eq
  refine ⟨⟨(x, y), he.symm⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact h.1 p.1 p.2

section Finite

variable [Fintype X] [Nonempty X]

theorem loss_mem_unit (hd : ∀ a b : X, dist a b ≤ 1) (w : X → X) :
    loss w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨loss_nonneg w, ?_⟩
  obtain ⟨x, y, he⟩ := loss_attained w
  rw [he]
  exact (sub_le_self _ dist_nonneg).trans (hd x y)

private theorem exists_max_word (g : Fin 2 → X → X) :
    ∃ w, Word g w ∧ ∀ v, Word g v → loss v ≤ loss w :=
  Set.exists_max_image {w | Word g w} loss (Set.toFinite _) ⟨id, Word.empty⟩

/-- Maximum over the finite set of transformations, including the identity. -/
noncomputable def maxWordLoss (g : Fin 2 → X → X) : ℝ :=
  loss (exists_max_word g).choose

theorem maxWordLoss_attained (g : Fin 2 → X → X) :
    ∃ w, Word g w ∧ loss w = maxWordLoss g :=
  ⟨_, (exists_max_word g).choose_spec.1, rfl⟩

theorem Word.loss_le_max {g : Fin 2 → X → X} {v : X → X} (hv : Word g v) :
    loss v ≤ maxWordLoss g :=
  (exists_max_word g).choose_spec.2 v hv

end Finite

variable {A : ℕ → Type*} [∀ n, MetricSpace (A n)] [∀ n, Fintype (A n)]
  [∀ n, Nonempty (A n)] {U : Ultrafilter ℕ} {π : ((n : ℕ) → A n) → X}

private theorem unit_limit (U : Ultrafilter ℕ) (d : ℕ → ℝ)
    (hd : ∀ n, d n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ L ∈ Set.Icc (0 : ℝ) 1, Tendsto d (↑U : Filter ℕ) (𝓝 L) :=
  isCompact_Icc.ultrafilter_le_nhds (U.map d)
    (le_principal_iff.mpr (Ultrafilter.mem_map.mpr (Eventually.of_forall hd)))

/-- Every sequence of short maps induces a short map whose maximum loss
is the ultralimit of the finite maxima. The maximizing pairs in the
finite factors provide a maximizing pair in the limit. -/
theorem Presents.distortion_limit (P : Presents U π)
    (hdiam : ∀ n (a b : A n), dist a b ≤ 1)
    (v : ∀ n, A n → A n) (hv : ∀ n, Short (v n)) :
    ∃ F, Short F ∧ Lifts π v F ∧ HasLoss F (distortion F) ∧
      Tendsto (fun n => loss (v n)) (↑U : Filter ℕ) (𝓝 (distortion F)) := by
  obtain ⟨F, hF, hl⟩ := P.descend v hv
  obtain ⟨t, _, ht⟩ := unit_limit U (fun n => loss (v n))
    (fun n => loss_mem_unit (hdiam n) (v n))
  have he := P.limit_loss hl ht
  exact ⟨F, hF, hl, he.distortion_eq.symm ▸ he, he.distortion_eq.symm ▸ ht⟩

variable {G : ∀ n, Fin 2 → A n → A n} {R : Fin 2 → X → X}

/-- Lemma 3. If the limiting maximum were positive, crossing half of it
would yield a limiting distortion strictly between zero and one. -/
theorem Presents.uniform_max (P : Presents U π)
    (hdiam : ∀ n (a b : A n), dist a b ≤ 1) (hgap : Gap X 1)
    (hG : ∀ n s, Short (G n s)) (hl : ∀ s, Lifts π (fun n => G n s) (R s))
    (hR : ∀ s, Isometry (R s)) :
    Tendsto (fun n => maxWordLoss (G n)) (↑U : Filter ℕ) (𝓝 0) := by
  classical
  let δ := fun n => max (loss (G n 0)) (loss (G n 1))
  have hδ (n : ℕ) : ∀ s, loss (G n s) ≤ δ n :=
    Fin.forall_fin_two.mpr ⟨le_max_left _ _, le_max_right _ _⟩
  have hlim : Tendsto δ (↑U : Filter ℕ) (𝓝 0) := by
    simpa only [max_self] using (P.loss_zero (hl 0) (hR 0)).max (P.loss_zero (hl 1) (hR 1))
  obtain ⟨L, ⟨h0, h1⟩, hL⟩ := unit_limit U (fun n => maxWordLoss (G n))
    (fun n => loss_mem_unit (hdiam n) (exists_max_word (G n)).choose)
  rcases h0.eq_or_lt with he | hpos
  · exact he.symm ▸ hL
  let t := L / 2
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hlarge := (tendsto_order.mp hL).1 t (by unfold t; linarith)
  have select : ∀ n, ∃ v, Word (G n) v ∧
      (t < maxWordLoss (G n) → t ≤ loss v ∧ loss v ≤ t + δ n) := by
    intro n
    by_cases hn : t < maxWordLoss (G n)
    · obtain ⟨w, hw, he⟩ := maxWordLoss_attained (G n)
      obtain ⟨v, hv, hb⟩ := crossing ht (hδ n) hw (hn.le.trans he.ge)
      exact ⟨v, hv, fun _ => hb⟩
    · exact ⟨id, .empty, fun h => (hn h).elim⟩
  choose v hv hb using select
  have bounds : ∀ᶠ n in (↑U : Filter ℕ), t ≤ loss (v n) ∧ loss (v n) ≤ t + δ n :=
    hlarge.mono hb
  have hupper : Tendsto (fun n => t + δ n) (↑U : Filter ℕ) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add hlim
  have hcross : Tendsto (fun n => loss (v n)) (↑U : Filter ℕ) (𝓝 t) :=
    tendsto_const_nhds.squeeze' hupper (bounds.mono fun _ h => h.1)
      (bounds.mono fun _ h => h.2)
  obtain ⟨F, hF, _, hD, hconv⟩ := P.distortion_limit hdiam v
    (fun n => (hv n).short (hG n))
  rw [tendsto_nhds_unique hconv hcross] at hD
  rcases hgap F hF with hi | ⟨x, y, hxy⟩
  · obtain ⟨x, y, he⟩ := hD.2
    rw [hi.dist_eq, sub_self] at he
    exact (ht.ne he.symm).elim
  · exact (ht'.not_ge (hxy.trans (hD.1 x y))).elim

/-- In particular, one may select a different word at every index. -/
theorem word_loss_zero
    (hmax : Tendsto (fun n => maxWordLoss (G n)) (↑U : Filter ℕ) (𝓝 0))
    {v : ∀ n, A n → A n} (hv : ∀ n, Word (G n) (v n)) :
    Tendsto (fun n => loss (v n)) (↑U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.squeeze hmax (fun _ => loss_nonneg _) (fun n => (hv n).loss_le_max)

#print axioms Presents.distortion_limit
#print axioms Presents.uniform_max
#print axioms word_loss_zero

end FiniteApproximation
