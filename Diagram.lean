import Logic

/-!
The parameters of the net enter only as truth constants of connectives.
The centre variables are bound by a single finite block of infima.
-/
noncomputable section
namespace FiniteApproximation.Logic

variable {X I : Type} [MetricSpace X] [Finite I] [Nonempty I]
  {R : Fin 2 → X → X} {r : ℝ}

private def centre (i : I) : Term (Fin 2) (I ⊕ Empty) := .var (.inl i)

def diagram (R : Fin 2 → X → X) (hd : ∀ a b : X, dist a b ≤ 1) (x : I → X)
    (r : ℝ) (hr : 0 < r) : Sentence (Fin 2) :=
  .infQ (I := I) (.join
    (.largest fun p : I × I =>
      error (dist (x p.1) (x p.2)) ⟨dist_nonneg, hd _ _⟩
        (.atom (centre p.1) (centre p.2)))
    (.join
      (.largest fun p : Fin 2 × I × I =>
        error (dist (R p.1 (x p.2.1)) (x p.2.2)) ⟨dist_nonneg, hd _ _⟩
          (.atom (.app p.1 (centre p.2.1)) (centre p.2.2)))
      (above r hr.le (.supQ (I := Unit) (.smallest fun i : I =>
        .atom (.var (.inl ())) (.var (.inr (.inl i))))))))

private def errors (R : Fin 2 → X → X) (x : I → X) (r : ℝ)
    {A : Type} [MetricSpace A] (G : Fin 2 → A → A) (b : I → A) : ℝ :=
  max (⨆ p : I × I, |dist (b p.1) (b p.2) - dist (x p.1) (x p.2)|)
    (max (⨆ p : Fin 2 × I × I,
      |dist (G p.1 (b p.2.1)) (b p.2.2) - dist (R p.1 (x p.2.1)) (x p.2.2)|)
      (max ((⨆ a : Unit → A, ⨅ i, dist (a ()) (b i)) - r) 0))

private theorem eval_diagram (hd : ∀ a b : X, dist a b ≤ 1) (x : I → X)
    (hr : 0 < r) {A : Type} [MetricSpace A] (G : Fin 2 → A → A) :
    value G (diagram R hd x r hr) = ⨅ b : I → A, errors R x r G b := by
  rfl

theorem diagram_zero [Nonempty X] (hd : ∀ a b : X, dist a b ≤ 1) (x : I → X)
    (hr : 0 < r) (net : ∀ z : X, ∃ i, dist z (x i) < r) :
    value R (diagram R hd x r hr) = 0 := by
  refine le_antisymm ?_ ((diagram R hd x r hr).bounds hd R Empty.elim).1
  rw [eval_diagram]
  refine ciInf_le_of_le (f := errors R x r R) ?_ x ?_
  · refine ⟨0, Set.forall_mem_range.mpr fun b => ?_⟩
    unfold errors
    exact (le_max_right _ (0 : ℝ)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · unfold errors
    refine max_le (ciSup_le fun p => ?_) (max_le (ciSup_le fun p => ?_)
      (max_le (sub_nonpos.mpr (ciSup_le fun a => ?_)) le_rfl))
    · simp
    · simp
    · obtain ⟨i, hi⟩ := net (a ())
      exact ciInf_le_of_le (Set.finite_range _).bddBelow i hi.le

/-- All estimates come from one sentence, including coverage of the whole factor. -/
theorem Pseudofinite.netModels [Nonempty X] (hp : Pseudofinite R)
    (hd : ∀ a b : X, dist a b ≤ 1) : NetModels R := by
  classical
  intro I _ _ x r hr hr' net
  obtain ⟨A, d, fin, ne, G, hA, hs, hv⟩ :=
    finite_witness hp (diagram_zero hd x hr net) hr hr'
  rw [eval_diagram] at hv
  obtain ⟨b, hb⟩ := exists_lt_of_ciInf_lt hv
  unfold errors at hb
  obtain ⟨h₁, hrest⟩ := max_lt_iff.mp hb
  obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hrest
  refine ⟨A, d, fin, ne, G, b, hA, hs, ?_, ?_, ?_⟩
  · intro i l
    exact ((le_ciSup (Set.finite_range _).bddAbove (i,l)).trans h₁.le)
  · intro s i l
    exact ((le_ciSup (Set.finite_range _).bddAbove (s,i,l)).trans h₂.le)
  · intro a
    have hc : (⨆ u : Unit → A, ⨅ i, dist (u ()) (b i)) < 2 * r := by
      linarith [(max_lt_iff.mp h₃).1]
    have h' : (⨅ i, dist a (b i)) < 2 * r :=
      lt_of_le_of_lt (le_ciSup (f := fun u : Unit → A => ⨅ i, dist (u ()) (b i))
        (Set.finite_range _).bddAbove (fun _ : Unit => a)) hc
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt h'
    exact ⟨i, hi.le⟩

#print axioms modulus_iff
#print axioms compact_pseudocompact
#print axioms Pseudofinite.netModels

end FiniteApproximation.Logic
