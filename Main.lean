import Article
import Clifford
import Transitivity
import GHLimit

/-! The sphere case of Gelander's obstruction and the theorem of the article. -/
namespace FiniteApproximation.SphereRotation
open Frame Logic Chordal

/-- No sequence of nonempty finite homogeneous metric spaces converges
to the normalized chordal two-sphere in Gromov–Hausdorff distance. -/
theorem gelander_sphere : GelanderSphere := by
  letI : Nonempty Sphere := Chordal.nonempty
  letI : ConnectedSpace Sphere := sphere_connected
  letI : Infinite Sphere := sphere_infinite
  rintro ⟨Y, d, fin, ne, H, hlim⟩
  obtain ⟨U, π, P⟩ := gh_presents hlim
  exact no_homogeneous (fun hu hs hc => constant_displacement hu hs hc) P H

/-- Two rotations of the normalized sphere separate the two notions. -/
theorem counterexample {α : ℝ} (h : Irrational α) :
    Pseudocompact (R α) ∧ ¬ Pseudofinite (R α) :=
  counterexample_of_gelander gelander_sphere h

#print axioms gelander_sphere
#print axioms counterexample

end FiniteApproximation.SphereRotation
