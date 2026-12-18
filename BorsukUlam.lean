import Chordal
import Rotations

/-!
# Borsuk–Ulam for the two-sphere

If a map separated all antipodes, the differences of its values would
define a nonvanishing odd function into the complex plane. Moving from
the north pole to the equator gives a continuous real argument there.
The intermediate value theorem then contradicts oddness.
-/

noncomputable section

open Real

namespace Chordal

/-- In a continuous family of nonvanishing complex functions on a compact
space, the parameters admitting a continuous real argument form a clopen
set. Near each parameter, the quotient by that slice stays in the slit plane,
so its principal argument transports any given lift in either direction. -/
private theorem lift_argument {T X : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [TopologicalSpace X] [CompactSpace X]
    {H : T × X → ℂ} (h : Continuous H) (hn : ∀ p, H p ≠ 0)
    {a : T} {c : ℂ} (ha : ∀ x, H (a, x) = c) (t : T) :
    ∃ f : X → ℝ, Continuous f ∧ ∀ x, (f x : Angle) = (Complex.arg (H (t, x)) : Angle) := by
  let S : Set T := {v | ∃ f : X → ℝ, Continuous f ∧
    ∀ x, (f x : Angle) = (Complex.arg (H (v, x)) : Angle)}
  have local_step (u : T) :
      ∃ A : Set T, IsOpen A ∧ u ∈ A ∧ ∀ v ∈ A, (v ∈ S ↔ u ∈ S) := by
    let R : T × X → ℂ := fun p => H p / H (u, p.2)
    have hR : Continuous R :=
      h.div (h.comp (continuous_const.prodMk continuous_snd)) (fun _ => hn _)
    have hin : ({u} : Set T) ×ˢ (Set.univ : Set X) ⊆ R ⁻¹' Complex.slitPlane := by
      rintro ⟨v, x⟩ ⟨hv, _⟩
      obtain rfl : v = u := hv
      change H (v, x) / H (v, x) ∈ Complex.slitPlane
      rw [div_self (hn _)]
      exact Complex.one_mem_slitPlane
    obtain ⟨A, B, hA, _, hu, hB, hAB⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (Complex.isOpen_slitPlane.preimage hR) hin
    refine ⟨A, hA, hu rfl, ?_⟩
    intro v hv
    let step : X → ℝ := fun x => Complex.arg (R (v, x))
    have hs : Continuous step := Complex.continuousOn_arg.comp_continuous
      (hR.comp (continuous_const.prodMk continuous_id)) (fun x => hAB ⟨hv, hB trivial⟩)
    have hsx (x) : (step x : Angle) =
        (Complex.arg (H (v, x)) : Angle) - (Complex.arg (H (u, x)) : Angle) :=
      Complex.arg_div_coe_angle (hn _) (hn _)
    constructor
    · rintro ⟨g, hg, hgx⟩
      refine ⟨fun x => g x - step x, hg.sub hs, fun x => ?_⟩
      rw [Angle.coe_sub, hgx, hsx, sub_sub_cancel]
    · rintro ⟨g, hg, hgx⟩
      refine ⟨fun x => step x + g x, hs.add hg, fun x => ?_⟩
      rw [Angle.coe_add, hgx, hsx, sub_add_cancel]
  have hS : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro u hu
      obtain ⟨A, hA, ha, he⟩ := local_step u
      exact ⟨A, fun v hv h => hu ((he v hv).mp h), hA, ha⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro u hu
      obtain ⟨A, hA, ha, he⟩ := local_step u
      exact ⟨A, fun v hv => (he v hv).mpr hu, hA, ha⟩
  have hne : S.Nonempty := ⟨a, fun _ => Complex.arg c, continuous_const, fun x => by rw [ha]⟩
  show t ∈ S
  rw [hS.eq_univ hne]
  trivial

private theorem equal_opposite (g : Angle → ℝ) (hg : Continuous g) :
    ∃ x, g x = g (x + π) := by
  letI : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  letI : PreconnectedSpace Angle := inferInstanceAs (PreconnectedSpace (AddCircle (2 * π)))
  have hk : Continuous (fun x : Angle => g (x + π)) :=
    hg.comp (continuous_id.add continuous_const)
  rcases le_total (g 0) (g π) with h | h
  · exact intermediate_value_univ₂ (a := 0) (b := (π : Angle)) hg hk
      (by simpa using h) (by simpa using h)
  · exact intermediate_value_univ₂ (a := (π : Angle)) (b := 0) hg hk
      (by simpa using h) (by simpa using h)

open FiniteApproximation.SphereRotation

private theorem pole (x : Angle) : sweep (0, x) = north := by
  apply Subtype.ext
  rw [sweep_coords]
  simp [north]

private theorem equator (x : Angle) :
    sweep (↑(π / 2 : ℝ), x + π) = -sweep (↑(π / 2 : ℝ), x) := by
  apply Subtype.ext
  change (sweep _).val = -(sweep _).val
  rw [sweep_coords, sweep_coords]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Angle.cos_add_pi, Angle.sin_add_pi]

/-- A nonvanishing odd function on the two-sphere would restrict to a
nonvanishing odd function on the equator with a continuous real argument. -/
private theorem odd_has_zero (d : Sphere → ℂ) (hd : Continuous d)
    (ho : ∀ x, d (-x) = -d x) : ∃ x, d x = 0 := by
  by_contra! hn
  letI : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  letI : CompactSpace Angle := inferInstanceAs (CompactSpace (AddCircle (2 * π)))
  letI : PreconnectedSpace Angle := inferInstanceAs (PreconnectedSpace (AddCircle (2 * π)))
  obtain ⟨g, hg, hgx⟩ := lift_argument (hd.comp continuous_sweep)
    (fun p => hn (sweep p)) (fun x => congrArg d (pole x)) (↑(π / 2 : ℝ) : Angle)
  obtain ⟨x, hx⟩ := equal_opposite g hg
  have heq := congrArg (fun r : ℝ => (r : Angle)) hx
  simp only [hgx, Function.comp_apply, equator, ho, Complex.arg_neg_coe_angle (hn _)] at heq
  exact Angle.pi_ne_zero (add_left_cancel (heq.symm.trans (add_zero _).symm))

theorem borsukUlam : BorsukUlam := by
  intro f hf
  let e : Plane ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])
  let F := e ∘ f ∘ rescale.symm
  have hF : Continuous F := e.continuous.comp (hf.comp rescale.symm.continuous)
  have hneg : Continuous (fun x : Sphere => -x) := by
    apply continuous_induced_rng.mpr
    exact continuous_subtype_val.neg
  obtain ⟨x, hx⟩ := odd_has_zero (fun x => F x - F (-x)) (hF.sub (hF.comp hneg))
    (fun x => by simp only [neg_neg, neg_sub])
  have hs : rescale.symm (-x) = -rescale.symm x := by
    apply rescale.injective
    rw [rescale_neg, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  refine ⟨rescale.symm x, ?_⟩
  rw [← hs]
  exact e.injective (sub_eq_zero.mp hx)

theorem sphere_gap : FiniteApproximation.Gap Sphere 1 := gap borsukUlam

/-- The literal maximum in the paper exists and is zero or one. -/
theorem distortion (F : Sphere → Sphere) (hF : FiniteApproximation.Short F) :
    ∃ D : ℝ, (D = 0 ∨ D = 1) ∧
      IsGreatest (Set.range fun p : Sphere × Sphere =>
        dist p.1 p.2 - dist (F p.1) (F p.2)) D := by
  rcases sphere_gap F hF with hi | ⟨x, y, hxy⟩
  · obtain ⟨x⟩ := nonempty
    refine ⟨0, Or.inl rfl, ⟨(x, x), by simp⟩, ?_⟩
    rintro _ ⟨⟨a, b⟩, rfl⟩
    simp [hi.dist_eq]
  · have hub (a b : Sphere) : dist a b - dist (F a) (F b) ≤ 1 :=
      (sub_le_self _ dist_nonneg).trans (diameter a b)
    refine ⟨1, Or.inr rfl, ⟨(x, y), le_antisymm (hub x y) hxy⟩, ?_⟩
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact hub a b

#print axioms borsukUlam
#print axioms sphere_gap
#print axioms distortion

end Chordal
