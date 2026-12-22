module

public import ANNS.ChapterIII.SerreTwistedSplit
public import ANNS.ChapterIII.SerreCompactFiniteness

/-! # ANNS III.2.121. Serre duality for arbitrary finite locally free coefficients on a compact manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

variable {M : Coefficients A} (h : Modules.FiniteLocallyFree M) (b : A.Pure n)
    [T2Space X] [CompactSpace X]

/-- Evaluate on the rank pieces, add the integrals and transport through
the canonical restriction isomorphism for the twisted dual. -/
def summed (q : ℕ) (hq : q ≤ n) :
    Group A M q ≃ₗ[ℂ] Module.Dual ℂ (Group A (twist b M) (n-q)) :=
  let _ := (ranks_finite h).fintype
  (((splitGroup h M q).trans (LinearEquiv.piCongrRight (localDuality h b q hq))).trans
    (LinearMap.lsum (M := ℂ) ℂ (fun i ↦ ↥(localTwisted h b (n-q) i)) ℂ)).trans
      (splitTwisted h b (n-q)).dualMap

def duality (q : ℕ) (hq : q ≤ n) :
    Group A M q ≃L[ℂ] StrongDual ℂ (Group A (twist b M) (n-q)) :=
  Group.upgrade (summed h b q hq) (lemma_2_121_i h q).1 (finiteTwisted h b (n-q))

theorem duality_apply (hq : q ≤ n)
    (x : Group A M q) (y : Group A (twist b M) (n-q)) :
    let _ := (ranks_finite h).fintype
    duality h b q hq x y =
      ∑ i, onLocus h b i q hq (splitGroup h M q x i) (splitTwisted h b (n-q) y i) := by
  let _ := (ranks_finite h).fintype
  change LinearMap.lsum (M := ℂ) ℂ (fun i ↦ ↥(localTwisted h b (n-q) i)) ℂ
    (fun i ↦ localDuality h b q hq i (splitGroup h M q x i)) (splitTwisted h b (n-q) y) = _
  rw [LinearMap.lsum_apply, LinearMap.sum_apply]
  rfl

include h in
theorem lemma_2_121_ii (q : ℕ) (hq : q ≤ n) :
    Nonempty (Group A M q ≃L[ℂ] StrongDual ℂ (Group A (twist b M) (n-q))) :=
  ⟨duality h b q hq⟩

end Serre

end ANNS.ChapterIII.ComplexGeometry
