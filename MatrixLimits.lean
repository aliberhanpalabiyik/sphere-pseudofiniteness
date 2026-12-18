import Frame

/-! Recover the limiting orthogonal maps from finite isometries, using
only distances between the coordinate points and their translates. -/
noncomputable section
namespace FiniteApproximation.Frame
open Chordal Filter
open scoped RealInnerProductSpace Topology

variable {B : ℕ → Type} [∀ i, MetricSpace (B i)]
    {U : Ultrafilter ℕ} {π : ((i : ℕ) → B i) → Sphere}

abbrev Sym (Y : Type) [MetricSpace Y] := Y ≃ᵢ Y

theorem finite_sym (Y : Type) [MetricSpace Y] [Finite Y] : Finite (Sym Y) :=
  Finite.of_injective (fun g : Sym Y => (g : Y → Y))
    (fun _ _ h => IsometryEquiv.ext fun x => congrFun h x)

theorem descend (P : Presents U π) (g : ∀ i, Sym (B i)) :
    ∃ u, Isometry u ∧ Lifts π (fun i => (g i : B i → B i)) u := by
  obtain ⟨u, _, hu⟩ := P.descend (fun i => (g i : B i → B i))
    (fun i a b => ((g i).isometry.dist_eq a b).le)
  refine ⟨u, Isometry.of_dist_eq fun x y => ?_, hu⟩
  obtain ⟨a, rfl⟩ := P.onto x
  obtain ⟨c, rfl⟩ := P.onto y
  have ha := P.metric (fun i => g i (a i)) (fun i => g i (c i))
  rw [← hu a, ← hu c]
  exact tendsto_nhds_unique ha ((P.metric a c).congr'
    (Eventually.of_forall fun i => ((g i).isometry.dist_eq _ _).symm))

theorem lift_prod {u v : Sphere → Sphere} {g h : ∀ i, Sym (B i)}
    (hu : Lifts π (fun i => (g i : B i → B i)) u)
    (hv : Lifts π (fun i => (h i : B i → B i)) v) :
    Lifts π (fun i => ((g i * h i) : B i → B i)) (u ∘ v) :=
  fun a => (hu (fun i => h i (a i))).trans (congrArg u (hv a))

def column {Y : Type} [MetricSpace Y] (a : J → Y) (z : Y) : Space :=
  ∑ j, (1 / 2 - dist (a j) z ^ 2 : ℝ) • b j

theorem column_limit (P : Presents U π) (a : J → ∀ i, B i)
    (ha : ∀ j, π (a j) = point j) (z : ∀ i, B i) :
    Tendsto (fun i => column (fun j => a j i) (z i)) (↑U : Filter ℕ)
      (𝓝 (π z : Space)) := by
  have h (j : J) : ⟪b j, (π z : Space)⟫ = 1 / 2 - dist (π (a j)) (π z) ^ 2 := by
    have hh := inner_eq (point j) (π z)
    change ⟪(1/2 : ℝ) • b j, (π z : Space)⟫ = _ at hh
    rw [real_inner_smul_left] at hh
    rw [ha]
    calc
      _ = 2 * ((1/2 : ℝ) * ⟪b j, (π z : Space)⟫) := by ring
      _ = _ := by rw [hh]; ring
  conv_rhs => rw [← expand (π z : Space)]
  simp_rw [h]
  unfold column
  apply tendsto_finset_sum
  intro j _
  exact ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
    ((P.metric (a j) z).pow 2)).smul (tendsto_const_nhds (x := b j))

def raw {Y : Type} [MetricSpace Y] (a : J → Y) (g : Sym Y) : Op :=
  matrix (fun j => (2 : ℝ) • column a (g (a j)))

theorem raw_limit (P : Presents U π) (a : J → ∀ i, B i)
    (ha : ∀ j, π (a j) = point j) (g : ∀ i, Sym (B i)) {u : Sphere → Sphere}
    (hu : Lifts π (fun i => (g i : B i → B i)) u) :
    Tendsto (fun i => raw (fun j => a j i) (g i)) (↑U : Filter ℕ) (𝓝 (extend u)) := by
  unfold raw extend
  apply tendsto_matrix
  intro j
  have hh := column_limit P a ha (fun i => g i (a j i))
  have he : π (fun i => g i (a j i)) = u (point j) := (hu (a j)).trans (congrArg u (ha j))
  rw [he] at hh
  exact tendsto_const_nhds.smul hh

/-- Subtracting the value at the identity normalizes the finite matrices. -/
theorem models (P : Presents U π) :
    ∃ Q : ∀ i, Sym (B i) → Op, (∀ i, Q i 1 = 1) ∧
      ∀ (g : ∀ i, Sym (B i)) (u : Sphere → Sphere),
        Lifts π (fun i => (g i : B i → B i)) u →
        Tendsto (fun i => Q i (g i)) (↑U : Filter ℕ) (𝓝 (extend u)) := by
  choose a ha using fun j => P.onto (point j)
  let T (i : ℕ) := raw (fun j => a j i)
  refine ⟨fun i g => T i g - T i 1 + 1, fun i => by simp, ?_⟩
  intro g u hu
  have hid : extend id = 1 := ext_sphere fun x => by
    rw [apply_sphere isometry_id]
    rfl
  have h := raw_limit P a ha (fun _ => 1) (u := id) (fun _ => rfl)
  rw [hid] at h
  simpa only [sub_add_cancel] using
    ((raw_limit P a ha g hu).sub h).add (tendsto_const_nhds (x := (1 : Op)))

/-- If every choice of one element at each index eventually satisfies
a test, then eventually every element passes the test. -/
theorem eventually_all {D : ℕ → Type} [∀ i, Nonempty (D i)] (p : ∀ i, D i → Prop)
    (h : ∀ x : ∀ i, D i, ∀ᶠ i in (↑U : Filter ℕ), p i (x i)) :
    ∀ᶠ i in (↑U : Filter ℕ), ∀ z, p i z := by
  classical
  by_contra hn
  have he := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  have ex (i) : ∃ z, (¬ ∀ y, p i y) → ¬ p i z := by
    by_cases hi : ∀ y, p i y
    · exact ⟨Classical.arbitrary (D i), fun hn => False.elim (hn hi)⟩
    · obtain ⟨z, hz⟩ := not_forall.mp hi
      exact ⟨z, fun _ => hz⟩
  choose x hx using ex
  obtain ⟨i, hi, hi'⟩ := (he.and (h x)).exists
  exact hx i hi hi'

variable {Q : ∀ i, Sym (B i) → Op}

theorem uniform (P : Presents U π)
    (ht : ∀ (g : ∀ i, Sym (B i)) (u : Sphere → Sphere),
      Lifts π (fun i => (g i : B i → B i)) u →
      Tendsto (fun i => Q i (g i)) (↑U : Filter ℕ) (𝓝 (extend u)))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in (↑U : Filter ℕ), (∀ g, ‖Q i g‖ ≤ 2) ∧
      ∀ g h, ‖Q i (g * h) - Q i g * Q i h‖ ≤ δ := by
  apply Eventually.and
  · apply eventually_all (fun i g => ‖Q i g‖ ≤ 2)
    intro g
    obtain ⟨u, hu, hl⟩ := descend P g
    exact ((ht g u hl).norm.eventually (gt_mem_nhds
      ((norm_extend hu).trans_lt (by norm_num : (1 : ℝ) < 2)))).mono fun _ h => le_of_lt h
  · apply eventually_all (fun i g => ∀ h, ‖Q i (g * h) - Q i g * Q i h‖ ≤ δ)
    intro g
    apply eventually_all (fun i h => ‖Q i (g i * h) - Q i (g i) * Q i h‖ ≤ δ)
    intro h
    obtain ⟨u, hu, hlu⟩ := descend P g
    obtain ⟨v, hv, hlv⟩ := descend P h
    have hh := ((ht (fun i => g i * h i) (u ∘ v) (lift_prod hlu hlv)).sub
      ((ht g u hlu).mul (ht h v hlv))).norm
    rw [prod hu hv, sub_self, norm_zero] at hh
    exact (hh.eventually (gt_mem_nhds hd)).mono fun _ hi => le_of_lt hi

#print axioms models
#print axioms uniform

end FiniteApproximation.Frame
