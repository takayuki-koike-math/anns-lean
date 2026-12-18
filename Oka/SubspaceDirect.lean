module

public import Oka.SubspaceCoherent
public import Oka.RestrictionObstruction

/-! For closed analytic subspaces the direct image preserves and reflects coherence, and the unit has coherent kernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
variable (h : AnalyticSubset B E) {K : SheafOfModules.{0} (B.induced E).R}

include b h

theorem push_coherent (k : Coherent (B.induced E).R K) :
    Coherent S (push (map D E) K) := by
  let _ := h.closed.isLocallyClosed.locallyCompactSpace
  have hp : IsProperMap (inclusion E) := h.closed.isClosedEmbedding_subtypeVal.isProperMap
  exact coherent_via_iso ((derived_zero (map D E) (finite h.closed)).app K).symm
    (grauert (lift D E) (atlas b (local_of_closed h)) b hp k 0)

include c in
theorem push_iff :
    Coherent S (push (map D E) K) ↔ Coherent (B.induced E).R K := by
  refine ⟨fun k => ?_,push_coherent D b h⟩
  have := back_iso D c K
  exact coherent_via_iso (asIso (back D c K)).symm (coherent D c b (local_of_closed h) k)

theorem kernel_coherent (k : Coherent S M) :
    Coherent S (kernel (unit D c M E)) :=
  Grauert.kernel_coherent _ k (push_coherent D b h (coherent D c b (local_of_closed h) k))
end Oka.Grauert.Restriction


