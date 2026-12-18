import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Distortion and compression of finite nonexpansive systems.
The metric on each finite space is arbitrary and may vary with the index.
-/

open Filter Function
open scoped Topology
namespace FiniteApproximation

variable {X S : Type*}

/-- Evaluation of finite words, including the empty word. -/
inductive Word (g : S → X → X) : (X → X) → Prop
  | empty : Word g id
  | step {w} (s : S) (hw : Word g w) : Word g (g s ∘ w)

variable {g : S → X → X} {v w : X → X}

theorem Word.generator (s : S) : Word g (g s) := .step s .empty

theorem Word.comp (hv : Word g v) (hw : Word g w) : Word g (v ∘ w) := by
  induction hv with
  | empty => exact hw
  | step s _ ih => exact .step s ih

theorem Word.iter (hw : Word g w) (n : ℕ) : Word g (w^[n]) := by
  induction n with
  | zero => exact .empty
  | succ n ih => exact ih.comp hw

section Metric

variable [MetricSpace X]

def Short (f : X → X) := ∀ x y, dist (f x) (f y) ≤ dist x y

theorem Short.comp (hv : Short v) (hw : Short w) : Short (v ∘ w) :=
  fun x y => (hv _ _).trans (hw x y)

theorem Word.short (hw : Word g w) (h : ∀ s, Short (g s)) : Short w := by
  induction hw with
  | empty => exact fun _ _ => le_rfl
  | step s _ ih => exact (h s).comp ih

variable [Fintype X] [Nonempty X]

/-- Maximum distance loss, with the diagonal included. -/
noncomputable def loss (f : X → X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : X × X => dist p.1 p.2 - dist (f p.1) (f p.2))

theorem loss_attained (w : X → X) :
    ∃ x y, loss w = dist x y - dist (w x) (w y) := by
  obtain ⟨⟨x, y⟩, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : X × X => dist p.1 p.2 - dist (w p.1) (w p.2))
  exact ⟨x, y, h⟩

theorem pair_le_loss (w : X → X) (x y : X) :
    dist x y - dist (w x) (w y) ≤ loss w :=
  Finset.le_sup' (fun p : X × X => dist p.1 p.2 - dist (w p.1) (w p.2))
    (Finset.mem_univ (x, y))

theorem loss_nonneg (w : X → X) : 0 ≤ loss w := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using pair_le_loss w x x

theorem loss_id : loss (id : X → X) = 0 := by
  obtain ⟨x, y, h⟩ := loss_attained (id : X → X)
  simpa using h

theorem loss_comp (v w : X → X) : loss (v ∘ w) ≤ loss w + loss v := by
  obtain ⟨x, y, h⟩ := loss_attained (v ∘ w)
  rw [h, comp_apply, comp_apply]
  linarith [pair_le_loss w x y, pair_le_loss v (w x) (w y)]

theorem loss_mono (hv : Short v) (w : X → X) : loss w ≤ loss (v ∘ w) := by
  obtain ⟨x, y, h⟩ := loss_attained w
  rw [h]
  exact (sub_le_sub_left (hv (w x) (w y)) _).trans (pair_le_loss (v ∘ w) x y)

/-- No bound on the number of intervening letters is assumed. The proof
actually uses only the upper bound on the increase in loss. -/
theorem crossing {t δ : ℝ} (ht : 0 < t) (hδ : ∀ s, loss (g s) ≤ δ)
    (hw : Word g w) (hlarge : t ≤ loss w) :
    ∃ v, Word g v ∧ t ≤ loss v ∧ loss v ≤ t + δ := by
  induction hw with
  | empty => rw [loss_id] at hlarge; exact absurd hlarge (not_le.mpr ht)
  | @step u s hu ih =>
    by_cases h : t ≤ loss u
    · exact ih h
    · exact ⟨_, .step s hu, hlarge,
        (loss_comp _ _).trans (add_le_add (le_of_not_ge h) (hδ s))⟩

theorem move_le_loss (he : ∀ a, w (w a) = w a) (x : X) : dist x (w x) ≤ loss w := by
  simpa [he x] using pair_le_loss w x (w x)

end Metric

section Monoid

variable [Finite X]

/-- Some positive iterate fixes every point of the range of an earlier
positive iterate. No group hypothesis is required. -/
theorem eventually_periodic (f : X → X) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ ∀ x, f^[k] (f^[m] x) = f^[m] x := by
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => f^[i + 1])
  have aux : ∀ a b : ℕ, a < b → f^[a + 1] = f^[b + 1] →
      ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ ∀ x, f^[k] (f^[m] x) = f^[m] x := by
    intro a b hab heq
    refine ⟨a + 1, b - a, by omega, by omega, fun x => ?_⟩
    rw [← iterate_add_apply, show b - a + (a + 1) = b + 1 by omega, ← heq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux i j hlt h
  · exact aux j i hgt h.symm

def LeastRank (g : S → X → X) (e : X → X) :=
  Word g e ∧ ∀ w, Word g w → (Set.range e).ncard ≤ (Set.range w).ncard

omit [Finite X] in
theorem exists_least (g : S → X → X) : ∃ f, LeastRank g f := by
  classical
  have hex : ∃ n : ℕ, ∃ f, Word g f ∧ (Set.range f).ncard = n := ⟨_, _, .empty, rfl⟩
  obtain ⟨f, hf, he⟩ := Nat.find_spec hex
  refine ⟨f, hf, fun w hw => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨w, hw, rfl⟩

omit [Finite X] in
theorem range_iterate_subset (f : X → X) {n : ℕ} (hn : 0 < n) :
    Set.range (f^[n]) ⊆ Set.range f := by
  cases n with
  | zero => omega
  | succ n =>
    rintro _ ⟨x, rfl⟩
    exact ⟨f^[n] x, (iterate_succ_apply' f n x).symm⟩

theorem least_idempotent (g : S → X → X) :
    ∃ e, LeastRank g e ∧ ∀ a, e (e a) = e a := by
  obtain ⟨f, hf, hmin⟩ := exists_least g
  obtain ⟨m, k, hm, hk, hfix⟩ := eventually_periodic f
  have hr : ∀ n : ℕ, 0 < n → Set.range (f^[n]) = Set.range f :=
    fun n hn => Set.eq_of_subset_of_ncard_le (range_iterate_subset f hn)
      (hmin _ (hf.iter n))
  refine ⟨f^[k], ⟨hf.iter k, fun w hw => ?_⟩, fun x => ?_⟩
  · rw [hr k hk]
    exact hmin _ hw
  · have hx : f^[k] x ∈ Set.range (f^[m]) := by
      rw [hr m hm, ← hr k hk]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    rw [← hy]
    exact hfix y

/-- On the range of e we can omit the rightmost e from ewe. -/
def compressed (e w : X → X) (x : Set.range e) : Set.range e :=
  ⟨e (w x.val), _, rfl⟩

theorem compressed_surj {e : X → X} (he : LeastRank g e) (hw : Word g w) :
    Surjective (compressed e w) := by
  have hr : Set.range (e ∘ w ∘ e) = Set.range e :=
    Set.eq_of_subset_of_ncard_le (Set.range_comp_subset_range _ _)
      (he.2 _ (he.1.comp (hw.comp he.1)))
  intro y
  have hy : y.val ∈ Set.range (e ∘ w ∘ e) := hr.symm ▸ y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨⟨e x, x, rfl⟩, Subtype.ext hx⟩

theorem compressed_bij {e : X → X} (he : LeastRank g e) (hw : Word g w) :
    Bijective (compressed e w) :=
  ⟨Finite.injective_iff_surjective.mpr (compressed_surj he hw), compressed_surj he hw⟩


/-- The images of *all* words, compressed one by one. Multiplying such
maps generally inserts an extra e and does not preserve concatenation. -/
def CompressedSet (g : S → X → X) (e : X → X) : Set (Set.range e → Set.range e) :=
  {u | ∃ w, Word g w ∧ compressed e w = u}

theorem compressed_group {e : X → X} (he : LeastRank g e)
    (hfix : ∀ a, e (e a) = e a) :
    id ∈ CompressedSet g e ∧
    (∀ v ∈ CompressedSet g e, ∀ w ∈ CompressedSet g e, v ∘ w ∈ CompressedSet g e) ∧
    ∀ v ∈ CompressedSet g e, ∃ w ∈ CompressedSet g e, v ∘ w = id ∧ w ∘ v = id := by
  have hid : id ∈ CompressedSet g e := by
    refine ⟨id, .empty, funext fun x => ?_⟩
    obtain ⟨a, ha⟩ := x.property
    apply Subtype.ext
    change e x.val = x.val
    rw [← ha, hfix]
  have hmul : ∀ v ∈ CompressedSet g e, ∀ w ∈ CompressedSet g e, v ∘ w ∈ CompressedSet g e := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact ⟨v ∘ e ∘ w, hv.comp (he.1.comp hw), rfl⟩
  refine ⟨hid, hmul, ?_⟩
  intro v hv
  have hvs : Surjective v := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact compressed_surj he hw
  have hiter : ∀ n : ℕ, v^[n] ∈ CompressedSet g e := by
    intro n
    induction n with
    | zero => exact hid
    | succ n ih => exact hmul _ ih _ hv
  obtain ⟨m, k, _, hk, h⟩ := eventually_periodic v
  have hperiod : ∀ x, v^[k] x = x := by
    intro x
    obtain ⟨z, rfl⟩ := hvs.iterate m x
    exact h z
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨_, hiter k, funext fun x => ?_, funext fun x => ?_⟩
    · exact (iterate_succ_apply' v k x).symm.trans (hperiod x)
    · exact (iterate_succ_apply v k x).symm.trans (hperiod x)

variable [MetricSpace X]

theorem finite_short_isometry (hf : Short w) (hs : Surjective w) : Isometry w := by
  obtain ⟨m, k, _, hk, hfix⟩ := eventually_periodic w
  have hperiod : ∀ x, w^[k] x = x := by
    intro x
    obtain ⟨a, rfl⟩ := hs.iterate m x
    exact hfix a
  have hit : ∀ n, Short (w^[n]) := by
    intro n
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact ih.comp hf
  cases k with
  | zero => omega
  | succ k =>
    rw [isometry_iff_dist_eq]
    intro x y
    refine le_antisymm (hf x y) ?_
    have h := hit k (w x) (w y)
    rwa [← iterate_succ_apply, ← iterate_succ_apply, hperiod, hperiod] at h

theorem compressed_isometry {e : X → X} (he : LeastRank g e) (hw : Word g w)
    (hg : ∀ s, Short (g s)) : Isometry (compressed e w) :=
  finite_short_isometry (fun x y => (he.1.short hg _ _).trans (hw.short hg x.val y.val))
    (compressed_surj he hw)

end Monoid

section Ultralimit

variable {I : Type*} {A : I → Type*} [∀ i, MetricSpace (A i)]
  [MetricSpace X] {U : Ultrafilter I} {π : ((i : I) → A i) → X}

/-- A distance-preserving identification of the metric ultraproduct with X,
expressed using the surjection from its unreduced product. -/
structure Presents (U : Ultrafilter I) (π : ((i : I) → A i) → X) : Prop where
  onto : Surjective π
  metric : ∀ a b, Tendsto (fun i => dist (a i) (b i)) (↑U : Filter I)
    (𝓝 (dist (π a) (π b)))

def Lifts (π : ((i : I) → A i) → X) (v : ∀ i, A i → A i) (F : X → X) :=
  ∀ a, π (fun i => v i (a i)) = F (π a)

/-- Geometric input. For each short map, either every pair is preserved,
or some pair loses at least c. -/
def Gap (X : Type*) [MetricSpace X] (c : ℝ) :=
  ∀ F : X → X, Short F → Isometry F ∨ ∃ x y, c ≤ dist x y - dist (F x) (F y)

theorem Presents.descend (P : Presents U π) (v : ∀ i, A i → A i) (hv : ∀ i, Short (v i)) :
    ∃ F, Short F ∧ Lifts π v F := by
  let V := fun a : ∀ i, A i => π (fun i => v i (a i))
  have h : ∀ a b, dist (V a) (V b) ≤ dist (π a) (π b) := by
    intro a b
    exact le_of_tendsto_of_tendsto
      (P.metric (fun i => v i (a i)) (fun i => v i (b i)))
      (P.metric a b) (Eventually.of_forall fun i => hv i _ _)
  choose r hr using P.onto
  refine ⟨V ∘ r, fun x y => ?_, fun a => ?_⟩
  · simpa only [hr] using h (r x) (r y)
  · apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    simpa only [hr, dist_self] using h a (r (π a))

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem Presents.loss_zero (P : Presents U π) {v : ∀ i, A i → A i}
    {F : X → X} (hl : Lifts π v F) (hf : Isometry F) :
    Tendsto (fun i => loss (v i)) (↑U : Filter I) (𝓝 0) := by
  choose x y hxy using fun i => loss_attained (v i)
  have h := (P.metric x y).sub (P.metric (fun i => v i (x i)) (fun i => v i (y i)))
  rw [hl x, hl y, hf.dist_eq, sub_self] at h
  exact h.congr' (Eventually.of_forall fun i => (hxy i).symm)


/-- Distortion is attained at a pair. This avoids any compactness
assumption on X at this stage. -/
def HasLoss (F : X → X) (t : ℝ) :=
  (∀ x y, dist x y - dist (F x) (F y) ≤ t) ∧
  ∃ x y, t = dist x y - dist (F x) (F y)

def Omissions (X : Type*) [MetricSpace X] :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧ ∀ F : X → X, Short F → ¬ HasLoss F t

theorem Gap.omissions {c : ℝ} (h : Gap X c) (hc : 0 < c) : Omissions X := by
  intro ε hε
  let t := min ε (c / 2)
  have ht : 0 < t := lt_min hε (by linarith)
  refine ⟨t, ht, min_le_left _ _, fun F hF hL => ?_⟩
  rcases h F hF with hi | ⟨x, y, hxy⟩
  · obtain ⟨x, y, heq⟩ := hL.2
    rw [hi.dist_eq, sub_self] at heq
    exact ht.ne heq.symm
  · have htc : t ≤ c / 2 := min_le_right _ _
    linarith [hL.1 x y]

theorem Presents.limit_loss (P : Presents U π) {v : ∀ i, A i → A i}
    {F : X → X} (hl : Lifts π v F) {t : ℝ}
    (ht : Tendsto (fun i => loss (v i)) (↑U : Filter I) (𝓝 t)) : HasLoss F t := by
  constructor
  · intro x y
    obtain ⟨a, rfl⟩ := P.onto x
    obtain ⟨b, rfl⟩ := P.onto y
    have h := (P.metric a b).sub (P.metric (fun i => v i (a i)) (fun i => v i (b i)))
    rw [hl a, hl b] at h
    exact le_of_tendsto_of_tendsto h ht (Eventually.of_forall fun i => pair_le_loss _ _ _)
  · choose x y hxy using fun i => loss_attained (v i)
    have h := (P.metric x y).sub (P.metric (fun i => v i (x i)) (fun i => v i (y i)))
    rw [hl x, hl y] at h
    exact ⟨π x, π y, tendsto_nhds_unique ht (h.congr' (Eventually.of_forall fun i => (hxy i).symm))⟩

variable [Finite S] {G : ∀ i, S → A i → A i} {R : S → X → X}

/-- A finite sum of the generator losses is a convenient upper bound on
each step and tends to zero. The words themselves may have arbitrary length. -/
theorem Presents.uniform (P : Presents U π) (homit : Omissions X)
    (hG : ∀ i s, Short (G i s)) (hl : ∀ s, Lifts π (fun i => G i s) (R s))
    (hR : ∀ s, Isometry (R s)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (↑U : Filter I), ∀ w, Word (G i) w → loss w < ε := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  obtain ⟨t, ht, htε, hforbid⟩ := homit ε hε
  let δ := fun i => ∑ s, loss (G i s)
  have hδ : ∀ i s, loss (G i s) ≤ δ i := by
    intro i s
    exact Finset.single_le_sum (f := fun u => loss (G i u)) (fun _ _ => loss_nonneg _)
      (Finset.mem_univ s)
  have hlim : Tendsto δ (↑U : Filter I) (𝓝 0) := by
    simpa [δ] using tendsto_finset_sum (f := fun s i => loss (G i s))
      (a := fun _ => (0 : ℝ)) Finset.univ (fun s _ => P.loss_zero (hl s) (hR s))
  by_contra hn
  have hbad := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  have hex : ∀ᶠ i in (↑U : Filter I), ∃ w, Word (G i) w ∧ t ≤ loss w ∧ loss w ≤ t + δ i := by
    filter_upwards [hbad] with i hb
    push_neg at hb
    obtain ⟨w, hw, hlarge⟩ := hb
    exact crossing ht (hδ i) hw (htε.trans hlarge)
  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp hex
  have select : ∀ i, ∃ w, Word (G i) w ∧ (i ∈ B → t ≤ loss w ∧ loss w ≤ t + δ i) := by
    intro i
    by_cases hi : i ∈ B
    · obtain ⟨w, hw, hw'⟩ := h i hi
      exact ⟨w, hw, fun _ => hw'⟩
    · exact ⟨_, .empty, fun hi' => False.elim (hi hi')⟩
  choose v hv hb using select
  have hboth : ∀ᶠ i in (↑U : Filter I), t ≤ loss (v i) ∧ loss (v i) ≤ t + δ i :=
    (eventually_mem_set.mpr hB).mono hb
  obtain ⟨F, hF, hlift⟩ := P.descend v (fun i => (hv i).short (hG i))
  have hupper : Tendsto (fun i => t + δ i) (↑U : Filter I) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add hlim
  exact hforbid F hF (P.limit_loss hlift (tendsto_const_nhds.squeeze' hupper
    (hboth.mono fun _ h' => h'.1) (hboth.mono fun _ h' => h'.2)))

/-- Project to the minimum-rank images, preserving the presentation and
the named generators. Both the underlying finite sets and their metrics
may depend on i. -/
theorem Presents.compress (P : Presents U π) (homit : Omissions X)
    (hG : ∀ i s, Short (G i s)) (hl : ∀ s, Lifts π (fun i => G i s) (R s))
    (hR : ∀ s, Isometry (R s)) :
    ∃ e : ∀ i, A i → A i,
      (∀ i, LeastRank (G i) (e i) ∧ ∀ x, e i (e i x) = e i x) ∧
      (∀ i s, Bijective (compressed (e i) (G i s)) ∧ Isometry (compressed (e i) (G i s))) ∧
      Presents U (fun x : ∀ i, Set.range (e i) => π (fun i => (x i).val)) ∧
      (∀ s, Lifts (fun x : ∀ i, Set.range (e i) => π (fun i => (x i).val))
        (fun i => compressed (e i) (G i s)) (R s)) := by
  choose e he hfix using fun i => least_idempotent (G i)
  have heπ : ∀ a, π (fun i => e i (a i)) = π a := by
    intro a
    apply Eq.symm
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    by_contra! hpos
    let ε := dist (π a) (π (fun i => e i (a i))) / 2
    have hlower : ε < dist (π a) (π (fun i => e i (a i))) := by
      unfold ε
      linarith
    have hε : 0 < ε := by unfold ε; linarith
    have h := (tendsto_order.mp (P.metric a (fun i => e i (a i)))).1 ε hlower
    obtain ⟨i, hi, hi'⟩ := (h.and (P.uniform homit hG hl hR hε)).exists
    exact (not_lt.mpr (move_le_loss (hfix i) (a i))) (lt_trans (hi' _ (he i).1) hi)
  refine ⟨e, fun i => ⟨he i, hfix i⟩, fun i s => ?_, ⟨?_, ?_⟩, fun s a => ?_⟩
  · exact ⟨compressed_bij (he i) (.generator s),
      compressed_isometry (he i) (.generator s) (hG i)⟩
  · intro x
    obtain ⟨a, rfl⟩ := P.onto x
    exact ⟨fun i => ⟨e i (a i), a i, rfl⟩, heπ a⟩
  · exact fun a b => P.metric (fun i => (a i).val) (fun i => (b i).val)
  · exact (heπ (fun i => G i s (a i).val)).trans (hl s (fun i => (a i).val))

end Ultralimit

/-- Abstract normalized chordal argument. The only topological hypothesis
`collision` is the part that uses Borsuk–Ulam on a punctured sphere. -/
theorem chordal_gap [MetricSpace X] (a : X → X)
    (ant : ∀ x y, 1 ≤ dist x y ↔ y = a x)
    (sum : ∀ x y, dist x y ^ 2 + dist x (a y) ^ 2 = 1)
    (collision : ∀ F : X → X, Short F → ¬Surjective F → ∃ x, F x = F (a x)) :
    Gap X 1 := by
  intro F hF
  by_cases hs : Surjective F
  · left
    have equiv : ∀ y, F (a y) = a (F y) := by
      intro y
      obtain ⟨z, hz⟩ := hs (a (F y))
      have h := (ant y z).mp (((ant _ _).mpr hz).trans (hF y z))
      rwa [← h]
    rw [isometry_iff_dist_eq]
    intro x y
    apply le_antisymm (hF x y)
    by_contra! h
    have h' := hF x (a y)
    rw [equiv] at h'
    have hsq : dist (F x) (F y) ^ 2 < dist x y ^ 2 := by
      nlinarith [dist_nonneg (x := F x) (y := F y)]
    have hsq' : dist (F x) (a (F y)) ^ 2 ≤ dist x (a y) ^ 2 := by
      nlinarith [dist_nonneg (x := F x) (y := a (F y))]
    linarith [sum x y, sum (F x) (F y)]
  · right
    obtain ⟨x, hx⟩ := collision F hF hs
    refine ⟨x, a x, ?_⟩
    rw [hx, dist_self, sub_zero]
    exact (ant _ _).mpr rfl

section Orbits

def orbit (g : S → X → X) (p : X) : Set X := {x | ∃ w, Word g w ∧ w p = x}

instance (g : S → X → X) (p : X) : Nonempty (orbit g p) :=
  ⟨⟨p, id, .empty, rfl⟩⟩

theorem Word.stable (hw : Word g w) (p : X) (x : orbit g p) : w x ∈ orbit g p := by
  obtain ⟨u, hu, he⟩ := x.property
  exact ⟨w ∘ u, hw.comp hu, congrArg w he⟩

theorem Word.bij (hw : Word g w) (h : ∀ s, Bijective (g s)) : Bijective w := by
  induction hw with
  | empty => exact bijective_id
  | step s _ ih => exact (h s).comp ih

def Homogeneous (X : Type*) [MetricSpace X] :=
  ∀ x y : X, ∃ f : X → X, Bijective f ∧ Isometry f ∧ f x = y

theorem orbit_homogeneous [Finite X] [MetricSpace X] (g : S → X → X) (p : X)
    (hg : ∀ s, Bijective (g s) ∧ Isometry (g s)) : Homogeneous (orbit g p) := by
  intro x y
  obtain ⟨v, hv, hx⟩ := x.property
  obtain ⟨w, hw, hy⟩ := y.property
  have hb : ∀ s, Bijective (g s) := fun s => (hg s).1
  have hs : ∀ s, Short (g s) := fun s a b => ((hg s).2.dist_eq a b).le
  obtain ⟨m, k, _, hk, hfix⟩ := eventually_periodic v
  obtain ⟨z, hz⟩ := (hv.bij hb).2.iterate m p
  have hperiod : v^[k] p = p := by
    simpa only [hz] using hfix z
  cases k with
  | zero => omega
  | succ k =>
    have hu : Word g (w ∘ v^[k]) := hw.comp (hv.iter k)
    let f := fun a : orbit g p => (⟨(w ∘ v^[k]) a, hu.stable p a⟩ : orbit g p)
    have hi : Injective f :=
      fun _ _ he => Subtype.ext ((hu.bij hb).1 (congrArg Subtype.val he))
    have hsurj := Finite.injective_iff_surjective.mp hi
    refine ⟨f, ⟨hi, hsurj⟩, finite_short_isometry (fun a b => hu.short hs a b) hsurj, ?_⟩
    apply Subtype.ext
    change w (v^[k] x.val) = y.val
    rw [← hx, ← iterate_succ_apply, hperiod, hy]

variable {I : Type*} {A : I → Type*} [∀ i, MetricSpace (A i)]
    [MetricSpace X] {U : Ultrafilter I} {π : ((i : I) → A i) → X}
    {G : ∀ i, S → A i → A i} {R : S → X → X}

omit [∀ i, MetricSpace (A i)] [MetricSpace X] in
theorem Word.lift (hw : Word R w) (hl : ∀ s, Lifts π (fun i => G i s) (R s)) :
    ∃ v : ∀ i, A i → A i, (∀ i, Word (G i) (v i)) ∧ Lifts π v w := by
  induction hw with
  | empty => exact ⟨fun _ => id, fun _ => .empty, fun _ => rfl⟩
  | step s _ ih =>
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨fun i => G i s ∘ v i, fun i => .step s (hv i), fun a => ?_⟩
    exact (hl s (fun i => v i (a i))).trans (congrArg (R s) (he a))

/-- Selecting nearest points in the finite orbits gives surjectivity of
the restricted metric projection whenever the limiting orbit is dense. -/
theorem Presents.restrictOrbit [∀ i, Finite (A i)] (P : Presents U π)
    (hl : ∀ s, Lifts π (fun i => G i s) (R s)) (p : ∀ i, A i)
    (hd : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ w, Word R w ∧ dist x (w (π p)) < ε) :
    Presents U (fun x : ∀ i, orbit (G i) (p i) => π (fun i => (x i).val)) := by
  refine ⟨?_, fun a b => P.metric (fun i => (a i).val) (fun i => (b i).val)⟩
  intro x
  obtain ⟨a, rfl⟩ := P.onto x
  choose b hb hmin using fun i =>
    Set.exists_min_image (orbit (G i) (p i)) (dist (a i)) (Set.toFinite _)
      ⟨p i, id, .empty, rfl⟩
  refine ⟨fun i => ⟨b i, hb i⟩, ?_⟩
  change π b = π a
  apply Eq.symm
  apply dist_eq_zero.mp
  refine le_antisymm ?_ dist_nonneg
  by_contra! hpos
  obtain ⟨w, hw, hlt⟩ := hd _ _ hpos
  obtain ⟨v, hv, he⟩ := hw.lift hl
  have h := le_of_tendsto_of_tendsto (P.metric a b) (P.metric a (fun i => v i (p i)))
    (Eventually.of_forall fun i => hmin i _ ⟨v i, hv i, rfl⟩)
  rw [he p] at h
  exact not_lt.mpr h hlt

open GromovHausdorff

/-- Finite nets in X yield approximate finite nets in the factors,
including the covering condition for *all* points of the factor. -/
theorem Presents.gh [CompactSpace X] [Nonempty X] [∀ i, CompactSpace (A i)]
    [∀ i, Nonempty (A i)] (P : Presents U π) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (↑U : Filter I), ghDist X (A i) < ε := by
  classical
  let δ := ε / 3
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨T, _, hT, hc⟩ :=
    finite_cover_balls_of_compact (X := X) isCompact_univ hδ
  letI : Finite T := hT
  have hnet : ∀ x : X, ∃ y : T, dist x y < δ := by
    intro x
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hc (Set.mem_univ x))
    obtain ⟨h, hd⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y, h⟩, hd⟩
  choose r hr using P.onto
  have covered : ∀ᶠ i in (↑U : Filter I), ∀ x : A i, ∃ y : T, dist x (r y i) ≤ δ := by
    by_contra hn
    have hb := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
    push_neg at hb
    obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp hb
    have hs : ∀ i, ∃ a : A i, i ∈ B → ∀ y : T, δ < dist a (r y i) := by
      intro i
      by_cases hi : i ∈ B
      · obtain ⟨a, ha⟩ := h i hi
        exact ⟨a, fun _ => ha⟩
      · exact ⟨Classical.arbitrary _, fun hi' => False.elim (hi hi')⟩
    choose a ha using hs
    obtain ⟨y, hy⟩ := hnet (π a)
    have hlim := P.metric a (r y)
    rw [hr] at hlim
    obtain ⟨i, hi, hi'⟩ := ((eventually_mem_set.mpr hB).and
      ((tendsto_order.mp hlim).2 δ hy)).exists
    exact not_lt.mpr (ha i hi y).le hi'
  have pairs : ∀ᶠ i in (↑U : Filter I), ∀ x y : T,
      |dist x y - dist (r x i) (r y i)| ≤ δ := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    have h := P.metric (r x) (r y)
    rw [hr, hr] at h
    filter_upwards [(tendsto_order.mp h).1 (dist x y - δ) (by change _ < dist x y; linarith),
      (tendsto_order.mp h).2 (dist x y + δ) (by change dist x y < _; linarith)] with i hi hi'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  filter_upwards [covered, pairs] with i hi hi'
  have h : ∀ x : X, ∃ y ∈ T, dist x y ≤ δ := by
    intro x
    obtain ⟨y, hy⟩ := hnet x
    exact ⟨y.val, y.property, hy.le⟩
  refine lt_of_le_of_lt (ghDist_le_of_approx_subsets (fun y : T => r y i) h hi hi') ?_
  unfold δ
  linarith

end Orbits

open GromovHausdorff

universe u

/-- The obstruction in geometric form. The hypotheses do not presume
either pseudofiniteness or that any finite generator is an isometry. -/
theorem Presents.homogeneous_approximation
    {I : Type*} {A : I → Type u} [∀ i, MetricSpace (A i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [Finite S]
    {U : Ultrafilter I} {π : ((i : I) → A i) → X}
    {G : ∀ i, S → A i → A i} {R : S → X → X}
    (P : Presents U π) (homit : Omissions X)
    (hG : ∀ i s, Short (G i s)) (hl : ∀ s, Lifts π (fun i => G i s) (R s))
    (hR : ∀ s, Isometry (R s)) (p : X)
    (hd : ∀ x : X, ∀ δ : ℝ, 0 < δ → ∃ w, Word R w ∧ dist x (w p) < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Type u) (_d : MetricSpace Y) (_fin : Finite Y) (_ne : Nonempty Y),
      Homogeneous Y ∧ ghDist X Y < ε := by
  obtain ⟨e, _, hiso, Q, hQ⟩ := P.compress homit hG hl hR
  obtain ⟨a, rfl⟩ := Q.onto p
  have H := Q.restrictOrbit hQ a hd
  obtain ⟨i, hi⟩ := (H.gh hε).exists
  exact ⟨orbit (fun s => compressed (e i) (G i s)) (a i), inferInstance,
    inferInstance, inferInstance, orbit_homogeneous _ _ (hiso i), hi⟩

#print axioms loss_comp
#print axioms loss_mono
#print axioms crossing
#print axioms least_idempotent
#print axioms finite_short_isometry
#print axioms compressed_isometry
#print axioms compressed_group
#print axioms chordal_gap
#print axioms Presents.descend
#print axioms Gap.omissions
#print axioms Presents.limit_loss
#print axioms Presents.uniform
#print axioms Presents.compress
#print axioms orbit_homogeneous
#print axioms Presents.restrictOrbit
#print axioms Presents.gh
#print axioms Presents.homogeneous_approximation

end FiniteApproximation

