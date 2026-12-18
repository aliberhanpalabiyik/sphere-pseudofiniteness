import Main
import OneRotation

/-! Check the theorem in the coordinates of the article. The wrapper keeps
the ordinary, unnormalized metric on Chordal.UnitSphere unchanged. -/
noncomputable section
namespace FiniteApproximation.SphereRotation.Paper
open Logic

def Points : Type := ↥Chordal.UnitSphere

def scale : Points ≃ X := Chordal.rescale.toEquiv

instance : MetricSpace Points := MetricSpace.induced scale scale.injective inferInstance

theorem metric (x y : Points) :
    dist x y = (1 / 2 : ℝ) * ‖(x : Chordal.UnitSphere).val - (y : Chordal.UnitSphere).val‖ :=
  Chordal.rescale_dist x y

theorem compact : CompactSpace Points := by
  have hi : Isometry scale.symm := isometry_iff_dist_eq.mpr fun x y => by
    change dist (scale (scale.symm x)) (scale (scale.symm y)) = dist x y
    rw [scale.apply_symm_apply, scale.apply_symm_apply]
  have hc := isCompact_range hi.continuous
  rw [scale.symm.surjective.range_eq] at hc
  exact ⟨hc⟩

def rotations (α : ℝ) (i : Fin 2) : Points → Points := unitR α i

theorem admissible (α : ℝ) :
    (∀ x y : Points, dist x y ≤ 1) ∧ (∀ i, Modulus (rotations α i)) := by
  have hd (x y : Points) : dist x y ≤ 1 := Chordal.diameter (scale x) (scale y)
  exact ⟨hd, fun i => (modulus_iff hd _).mpr fun x y =>
    le_of_eq ((metric (rotations α i x) (rotations α i y)).trans
      ((unitR_preserves_dist α i x y).trans (metric x y).symm))⟩

section Transport
variable {S V : Type} {F : S → Points → Points} {G : S → X → X}
  (h : ∀ i x, scale (F i x) = G i (scale x))

include h in
private theorem term (t : Term S V) (v : V → Points) :
    scale (t.eval F v) = t.eval G (scale ∘ v) := by
  induction t with
  | var => rfl
  | app i a ih => simp only [Term.eval, h, ih]

private theorem tuples (I : Type) :
    Function.Surjective (fun u : I → Points => scale ∘ u) :=
  fun v => ⟨scale.symm ∘ v, funext fun _ => scale.apply_symm_apply _⟩

private theorem extend {I : Type} (u : I → Points) (v : V → Points) :
    scale ∘ Sum.elim u v = Sum.elim (scale ∘ u) (scale ∘ v) := by
  funext i
  cases i <;> rfl

include h in
theorem formula (p : Formula S V) (v : V → Points) :
    p.eval F v = p.eval G (scale ∘ v) := by
  induction p with
  | atom a b =>
    change dist (scale (a.eval F v)) (scale (b.eval F v)) = _
    rw [term h, term h]
    rfl
  | conn c hc hb p ih => simp only [Formula.eval, ih]
  | join p q hp hq => simp only [Formula.eval, hp, hq]
  | largest p ih => simp only [Formula.eval, ih]
  | smallest p ih => simp only [Formula.eval, ih]
  | @supQ V I _ p ih =>
    simp only [Formula.eval, ih, extend]
    exact (tuples I).iSup_comp (fun u => p.eval G (Sum.elim u (scale ∘ v)))
  | @infQ V I _ p ih =>
    simp only [Formula.eval, ih, extend]
    exact (tuples I).iInf_comp (fun u => p.eval G (Sum.elim u (scale ∘ v)))

include h in
theorem sentence (σ : Sentence S) : value F σ = value G σ := by
  have he : scale ∘ (Empty.elim : Empty → Points) = Empty.elim := funext fun i => i.elim
  simpa only [value, he] using formula h σ Empty.elim
end Transport

theorem unit_counterexample {α : ℝ} (hα : Irrational α) :
    Pseudocompact (rotations α) ∧ ¬ Pseudofinite (rotations α) := by
  have he (σ : Sentence (Fin 2)) : value (rotations α) σ = value (R α) σ :=
    sentence (fun i x => rescale_unitR α i x) σ
  obtain ⟨hc, hf⟩ := counterexample hα
  exact ⟨fun σ H => (he σ).trans (hc σ H),
    fun hp => hf fun σ H => (he σ).symm.trans (hp σ H)⟩

theorem unit_one_generator (α : ℝ) (i : Fin 2) :
    Pseudofinite (fun _ : Unit => rotations α i) := by
  intro σ H
  have he : value (fun _ : Unit => rotations α i) σ = value (fun _ : Unit => R α i) σ :=
    sentence (fun _ x => rescale_unitR α i x) σ
  exact he.trans (one_generator α i σ H)

instance : Nonempty Points := ⟨unitNorth⟩

/-- info: 'FiniteApproximation.SphereRotation.Paper.unit_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_counterexample

/-- info: 'FiniteApproximation.SphereRotation.Paper.unit_one_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_one_generator

#print axioms metric
#print axioms compact
#print axioms admissible
#print axioms sentence
#check unit_counterexample
#check unit_one_generator

end FiniteApproximation.SphereRotation.Paper
