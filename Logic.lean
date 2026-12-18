import Presentation
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UnitInterval

/-!
The symbol type S indexes unary operations. The theorem uses Fin 2 and
the closing remark uses Unit. Quantifying a finite tuple at once is convenient for nets.
Truth values are real numbers in [0,1]. A connective is a continuous
function on the real product preserving the cube. This includes every
continuous connective on the cube, by precomposing with coordinatewise
clamping. Nonempty finite maxima and minima are included as primitives.
-/

noncomputable section
namespace FiniteApproximation
namespace Logic

variable {S X V : Type} [MetricSpace X]

def Modulus (f : X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x y, dist x y < ε → dist (f x) (f y) ≤ ε

theorem modulus_iff (hd : ∀ x y : X, dist x y ≤ 1) (f : X → X) :
    Modulus f ↔ Short f := by
  constructor
  · intro h x y
    by_contra! hlt
    let ε := (dist x y + dist (f x) (f y)) / 2
    have h₁ : dist x y < ε := by unfold ε; linarith
    have h₂ : ε < dist (f x) (f y) := by unfold ε; linarith
    exact h₂.not_ge (h ε (dist_nonneg.trans_lt h₁) (h₂.le.trans (hd _ _)) x y h₁)
  · intro h ε _ _ x y hxy
    exact (h x y).trans hxy.le

inductive Term (S V : Type)
  | var (v : V)
  | app (s : S) (t : Term S V)

def Term.eval (G : S → X → X) (v : V → X) : Term S V → X
  | .var i => v i
  | .app s t => G s (t.eval G v)

inductive Formula (S : Type) : Type → Type 1
  | atom {V : Type} (a b : Term S V) : Formula S V
  | conn {V I : Type} [Finite I] (c : (I → ℝ) → ℝ) (hc : Continuous c)
      (hb : ∀ u, (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) → c u ∈ Set.Icc (0 : ℝ) 1)
      (args : I → Formula S V) : Formula S V
  | join {V : Type} (p q : Formula S V) : Formula S V
  | largest {V I : Type} [Finite I] [Nonempty I] (p : I → Formula S V) : Formula S V
  | smallest {V I : Type} [Finite I] [Nonempty I] (p : I → Formula S V) : Formula S V
  | supQ {V I : Type} [Finite I] (p : Formula S (I ⊕ V)) : Formula S V
  | infQ {V I : Type} [Finite I] (p : Formula S (I ⊕ V)) : Formula S V

def Formula.eval (G : S → X → X) : {V : Type} → Formula S V → (V → X) → ℝ
  | _, .atom a b, v => dist (a.eval G v) (b.eval G v)
  | _, @Formula.conn _ _ _ _ c _ _ p, v => c fun i => (p i).eval G v
  | _, .join p q, v => max (p.eval G v) (q.eval G v)
  | _, @Formula.largest _ _ _ _ _ p, v => ⨆ i, (p i).eval G v
  | _, @Formula.smallest _ _ _ _ _ p, v => ⨅ i, (p i).eval G v
  | _, @Formula.supQ _ _ _ _ p, v => ⨆ u, p.eval G (Sum.elim u v)
  | _, @Formula.infQ _ _ _ _ p, v => ⨅ u, p.eval G (Sum.elim u v)

private theorem sup_bounds {I : Type} [Nonempty I] {f : I → ℝ}
    (h : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) : (⨆ i, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨(h i).1.trans (le_ciSup (by exact ⟨1, Set.forall_mem_range.mpr fun j => (h j).2⟩) i),
    ciSup_le fun j => (h j).2⟩

private theorem inf_bounds {I : Type} [Nonempty I] {f : I → ℝ}
    (h : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) : (⨅ i, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨le_ciInf fun j => (h j).1, (ciInf_le
    (by exact ⟨0, Set.forall_mem_range.mpr fun j => (h j).1⟩) i).trans (h i).2⟩

theorem Formula.bounds [Nonempty X] (hd : ∀ x y : X, dist x y ≤ 1) (G : S → X → X)
    (p : Formula S V) (v : V → X) : p.eval G v ∈ Set.Icc (0 : ℝ) 1 := by
  induction p with
  | atom a b => exact ⟨dist_nonneg, hd _ _⟩
  | conn c hc hb p ih => exact hb _ fun i => ih i v
  | join p q hp hq =>
    exact ⟨(hp v).1.trans (le_max_left _ _), max_le (hp v).2 (hq v).2⟩
  | largest p ih => exact sup_bounds fun i => ih i v
  | smallest p ih => exact inf_bounds fun i => ih i v
  | supQ p ih => exact sup_bounds fun u => ih (Sum.elim u v)
  | infQ p ih => exact inf_bounds fun u => ih (Sum.elim u v)

abbrev Sentence (S : Type) := Formula S Empty

def value (G : S → X → X) (σ : Sentence S) : ℝ := σ.eval G Empty.elim

def Pseudofinite (R : S → X → X) : Prop :=
  ∀ σ : Sentence S, (∀ (A : Type) [MetricSpace A] [Fintype A] [Nonempty A]
    (G : S → A → A), (∀ a b : A, dist a b ≤ 1) → (∀ s, Modulus (G s)) →
    value G σ = 0) → value R σ = 0

def Pseudocompact (R : S → X → X) : Prop :=
  ∀ σ : Sentence S, (∀ (A : Type) [MetricSpace A] [CompactSpace A] [Nonempty A]
    (G : S → A → A), (∀ a b : A, dist a b ≤ 1) → (∀ s, Modulus (G s)) →
    value G σ = 0) → value R σ = 0

theorem compact_pseudocompact [CompactSpace X] [Nonempty X]
    {R : S → X → X} (hd : ∀ x y : X, dist x y ≤ 1)
    (hR : ∀ s, Short (R s)) : Pseudocompact R :=
  fun _ h => h X R hd (fun s => (modulus_iff hd _).mpr (hR s))

def above (r : ℝ) (hr : 0 ≤ r) (p : Formula S V) : Formula S V :=
  .conn (fun u : Unit → ℝ => max (u () - r) 0)
    (((continuous_apply ()).sub continuous_const).max continuous_const)
    (fun _ hu => ⟨le_max_right _ _, max_le ((sub_le_self _ hr).trans (hu ()).2) zero_le_one⟩)
    (fun _ => p)

def below (r : ℝ) (hr : r ≤ 1) (p : Formula S V) : Formula S V :=
  .conn (fun u : Unit → ℝ => max (r - u ()) 0)
    ((continuous_const.sub (continuous_apply ())).max continuous_const)
    (fun _ hu => ⟨le_max_right _ _, max_le ((sub_le_self _ (hu ()).1).trans hr) zero_le_one⟩)
    (fun _ => p)

def error (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (p : Formula S V) : Formula S V :=
  .conn (fun u : Unit → ℝ => |u () - c|)
    ((continuous_apply ()).sub continuous_const).abs
    (fun u hu => ⟨abs_nonneg _, abs_le.mpr
      ⟨by linarith [(hu ()).1, hc.2], by linarith [(hu ()).2, hc.1]⟩⟩) (fun _ => p)

theorem finite_witness {R : S → X → X} (h : Pseudofinite R) {σ : Sentence S}
    (hσ : value R σ = 0) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ (A : Type) (_d : MetricSpace A) (_fin : Fintype A) (_ne : Nonempty A)
      (G : S → A → A), (∀ a b : A, dist a b ≤ 1) ∧ (∀ s, Short (G s)) ∧ value G σ < r := by
  by_contra! hn
  have wrong := h (below r hr' σ) (by
    intro A d f ne G hd hg
    change max (r - value G σ) 0 = 0
    exact max_eq_right (sub_nonpos.mpr (hn A d f ne G hd
      (fun s => (modulus_iff hd _).mp (hg s)))))
  change max (r - value R σ) 0 = 0 at wrong
  rw [hσ, sub_zero, max_eq_left hr.le] at wrong
  exact hr.ne' wrong

end Logic
end FiniteApproximation
