import MatrixLimits
import Stability
import Commutator

/-! Small elements of the limiting action commute. -/
noncomputable section
namespace FiniteApproximation.Frame
open Chordal Filter Function
open scoped Topology

variable {B : ℕ → Type} [∀ i, MetricSpace (B i)]
    {U : Ultrafilter ℕ} {π : ((i : ℕ) → B i) → Sphere}

/-- Small isometries lifted from a sequence of finite groups commute.
First approximate the groups by matrices, then correct the defect
and use the small-commutator estimate. -/
theorem commute [∀ i, Finite (B i)] (P : Presents U π)
    {a b : ∀ i, Sym (B i)} {u v : Sphere → Sphere} (hu : Isometry u) (hv : Isometry v)
    (lu : Lifts π (fun i => (a i : B i → B i)) u)
    (lv : Lifts π (fun i => (b i : B i → B i)) v)
    (su : ∀ x, dist (u x) x < 1 / 1000) (sv : ∀ x, dist (v x) x < 1 / 1000) :
    u ∘ v = v ∘ u := by
  classical
  obtain ⟨Q, h1, ht⟩ := models P
  have small {w : Sphere → Sphere} {c : ∀ i, Sym (B i)} (hw : Isometry w)
      (lw : Lifts π (fun i => (c i : B i → B i)) w)
      (sw : ∀ x, dist (w x) x < 1 / 1000) :
      ∀ᶠ i in (↑U : Filter ℕ), ‖Q i (c i) - 1‖ < 1 / 200 :=
    ((ht c w lw).sub tendsto_const_nhds).norm.eventually
      (gt_mem_nhds ((near hw sw).trans_lt (by norm_num : (1:ℝ) / 500 < 1 / 200)))
  have ht' := (ht (fun i => a i * b i) (u ∘ v) (lift_prod lu lv)).dist
    (ht (fun i => b i * a i) (v ∘ u) (lift_prod lv lu))
  have he : extend (u ∘ v) = extend (v ∘ u) := by
    by_contra hn
    let d := dist (extend (u ∘ v)) (extend (v ∘ u))
    have hd : 0 < d := dist_pos.mpr hn
    let δ := min (d / 100) (1 / 10000)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ₁ : δ ≤ d / 100 := min_le_left _ _
    have hδ₂ : δ ≤ 1 / 10000 := min_le_right _ _
    have sep := ht'.eventually (lt_mem_nhds (show d/2 < d by linarith))
    obtain ⟨i, ⟨⟨hQ, hm⟩, ha, hb⟩, hs⟩ :=
      (((uniform P ht hδ).and ((small hu lu su).and (small hv lv sv))).and sep).exists
    letI : Finite (Sym (B i)) := finite_sym _
    letI : Fintype (Sym (B i)) := Fintype.ofFinite _
    obtain ⟨A, hA1, hAm, hclose⟩ := stability hδ (by linarith) (h1 i) hQ hm
    have bd (g) : ‖A g‖ ≤ 3 := by
      have hb := dist_triangle (A g) (Q i g) 0
      rw [dist_zero_right, dist_eq_norm, dist_zero_right] at hb
      linarith [hclose g, hQ g]
    have sm (g) (hg : ‖Q i g - 1‖ < 1 / 200) : ‖A g - 1‖ < 1 / 100 := by
      have hb := dist_triangle (A g) (Q i g) 1
      simp only [dist_eq_norm] at hb
      linarith [hclose g]
    have key := small_commute A hA1 hAm bd (sm (a i) ha) (sm (b i) hb)
    have htri := dist_triangle (Q i (a i * b i)) (A (a i * b i)) (Q i (b i * a i))
    rw [dist_comm (Q i (a i * b i)) (A (a i * b i)), key] at htri
    have hleft := hclose (a i * b i)
    rw [key] at hleft
    change d/2 < dist (Q i (a i * b i)) (Q i (b i * a i)) at hs
    simp only [dist_eq_norm] at htri hs
    linarith [hclose (b i * a i)]
  funext x
  apply Subtype.ext
  exact (apply_sphere (hu.comp hv) x).symm.trans
    ((congrArg (fun T : Op => T (x : Space)) he).trans (apply_sphere (hv.comp hu) x))

#print axioms commute

end FiniteApproximation.Frame
