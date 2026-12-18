import Logic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Sentence values in a metric presentation

We prove the direction of the ultraproduct criterion needed for the closing
remark. Surjectivity of the presentation lets us compare a sequence of
maximizing tuples with every tuple in the target.
-/

open Filter Function
open scoped Topology
namespace FiniteApproximation.Logic

/-- An extremum in every finite factor gives an extremum in the limit.
Taking the order dual gives the infimum case. -/
private theorem tendsto_extremum {L : Type} [ConditionallyCompleteLinearOrder L]
    [TopologicalSpace L] [OrderTopology L] {U : Ultrafilter ℕ}
    {B : ℕ → Type} [∀ n, Finite (B n)] [∀ n, Nonempty (B n)]
    {Y : Type} [Nonempty Y] (p : (∀ n, B n) → Y) (hp : Surjective p)
    (g : ∀ n, B n → L) (f : Y → L)
    (h : ∀ b, Tendsto (fun n => g n (b n)) (↑U : Filter ℕ) (𝓝 (f (p b)))) :
    Tendsto (fun n => ⨆ b, g n b) (↑U : Filter ℕ) (𝓝 (⨆ y, f y)) := by
  choose b hb using fun n => exists_eq_ciSup_of_finite (f := g n)
  have hmax : ∀ y, f y ≤ f (p b) := by
    intro y
    obtain ⟨a, rfl⟩ := hp y
    apply le_of_tendsto_of_tendsto (h a) (h b)
    exact Eventually.of_forall fun n => (Finite.le_ciSup (g n) (a n)).trans_eq (hb n).symm
  have he : (⨆ y, f y) = f (p b) :=
    le_antisymm (ciSup_le hmax)
      (le_ciSup (show BddAbove (Set.range f) from
        ⟨_, Set.forall_mem_range.mpr hmax⟩) (p b))
  rw [he]
  exact (h b).congr hb

variable {S X V : Type} {R : S → X → X} {A : ℕ → Type} {U : Ultrafilter ℕ}
  {π : (∀ n, A n) → X} {G : ∀ n, S → A n → A n}

/-- Project an assignment one variable at a time. -/
private def project (π : (∀ n, A n) → X) (v : ∀ n, V → A n) : V → X :=
  fun i => π (fun n => v n i)

private theorem project_surj (h : Surjective π) : Surjective (project (V := V) π) := by
  intro v
  choose a ha using fun i => h (v i)
  exact ⟨fun n i => a i n, funext ha⟩

private theorem project_sum {I : Type} (u : ∀ n, I → A n) (v : ∀ n, V → A n) :
    project π (fun n => Sum.elim (u n) (v n)) = Sum.elim (project π u) (project π v) := by
  funext i
  cases i <;> rfl

private theorem project_term (hl : ∀ s, Lifts π (fun n => G n s) (R s))
    (v : ∀ n, V → A n) (t : Term S V) :
    π (fun n => t.eval (G n) (v n)) = t.eval R (project π v) := by
  induction t with
  | var => rfl
  | app s t ih => simp only [Term.eval, hl s _, ih]

variable [MetricSpace X] [Nonempty X] [∀ n, MetricSpace (A n)]
  [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]

/-- Transfer for all formulas, including blocks of quantifiers. -/
theorem Formula.transfer (P : Presents U π) (hl : ∀ s, Lifts π (fun n => G n s) (R s))
    (φ : Formula S V) (v : ∀ n, V → A n) :
    Tendsto (fun n => φ.eval (G n) (v n)) (↑U : Filter ℕ)
      (𝓝 (φ.eval R (fun i => π (fun n => v n i)))) := by
  change Tendsto _ _ (𝓝 (φ.eval R (project π v)))
  induction φ with
  | atom a b =>
    simp only [Formula.eval, ← project_term hl]
    exact P.metric _ _
  | conn c hc _ p ih =>
    exact (hc.tendsto _).comp (tendsto_pi_nhds.mpr fun i => ih i v)
  | join p q hp hq => exact (hp v).max (hq v)
  | @largest V I _ _ p ih =>
    letI := Fintype.ofFinite I
    simp only [Formula.eval, ← Finset.sup'_univ_eq_ciSup]
    exact Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ => ih i v
  | @smallest V I _ _ p ih =>
    letI := Fintype.ofFinite I
    simp only [Formula.eval, ← Finset.inf'_univ_eq_ciInf]
    exact Tendsto.finset_inf'_nhds_apply Finset.univ_nonempty fun i _ => ih i v
  | @supQ V I _ p ih =>
    simp only [Formula.eval]
    refine tendsto_extremum (L := ℝ) (project (V := I) π) (project_surj P.onto) _ _ ?_
    intro u
    simpa only [project_sum] using ih (fun n => Sum.elim (u n) (v n))
  | @infQ V I _ p ih =>
    simp only [Formula.eval]
    refine tendsto_extremum (L := ℝᵒᵈ) (project (V := I) π) (project_surj P.onto) _ _ ?_
    intro u
    simpa only [project_sum] using ih (fun n => Sum.elim (u n) (v n))

/-- The finite diagram estimates suffice for pseudofiniteness. -/
theorem pseudofinite_of_netModels [CompactSpace X]
    (hR : ∀ s, Short (R s)) (hp : NetModels R) : Pseudofinite R := by
  obtain ⟨A, d, fin, ne, U, π, G, _, hd, P, hG, hl⟩ := presentation hR hp
  intro σ hσ
  have h := σ.transfer P hl (fun _ => Empty.elim)
  have he : (fun i : Empty => π (fun _ => Empty.elim i)) = Empty.elim :=
    funext fun i => i.elim
  rw [he] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr ?_)
  intro n
  exact (hσ (A n) (G n) (hd n) fun s => (modulus_iff (hd n) _).mpr (hG n s)).symm

#print axioms Formula.transfer
#print axioms pseudofinite_of_netModels

end FiniteApproximation.Logic
