module

public import ANNS.ChapterIII.TrimInducedMass

/-! # ANNS III.2.100. Shrinking the test region and the region of the potential simultaneously -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Family

variable (P : Family p n)

variable {D : Set (H n)}

def trim (hc : IsClosed D) : Family p n :=
  ⟨P.ι,P.fintype,fun i ↦ (P.sheet i).trim hc⟩

theorem trim_admissible (hc : IsClosed D) (ha : P.Admissible u) :
    (P.trim hc).Admissible u := fun i ↦ (P.sheet i).trim_admissible hc (ha i)

theorem trim_mass (hc : IsClosed D) (hg : P.L1 g) : (P.trim hc).L1 g :=
  fun i ↦ (P.sheet i).trim_mass hc (hg i)

theorem trim_inside (hc : IsClosed D) (hs : D ⊆ V) : (P.trim hc).Inside V :=
  fun _ _ hz ↦ hs hz.2

theorem trim_integral (hi : Ω ≤ U) (hc : IsClosed D) (hs : (Ω : Set (H n)) ⊆ D)
    (hg : P.L1 g) (η : Field (Test Ω) n) :
    P.functional U hg (push hi η) = (P.trim hc).functional Ω (P.trim_mass hc hg) η := by
  rw [functional_apply,functional_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (P.sheet i).trim_integral hi hc hs (hg i) η

theorem trim_weighted (hi : Ω ≤ U) (hc : IsClosed D) (hs : (Ω : Set (H n)) ⊆ D)
    (hg : P.L1 g) :
    PotentialCurrent.restrict hi (P.weighted U hg) =
      (P.trim hc).weighted Ω (P.trim_mass hc hg) := by
  apply action_ext
  intro φ w
  rw [restrict_action,weighted_action,weighted_action,P.trim_integral hi hc hs]

end Family

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
