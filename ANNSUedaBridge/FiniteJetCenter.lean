module

public import ANNSUedaBridge.FiniteJetQuotient
public import Mathlib.Topology.Sheaves.Functors

/-! # ANNS IV.2.21–22. Comparison of the closed-subspace sheaf on the same fixed center in every degree -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace JetStage


def sameCenter {S T : Set R.space} (e : S = T) : TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom ⟨fun p => ⟨p.val,e.le p.property⟩,continuous_subtypeVal.subtype_mk _⟩

def transport (J : DefiningIdeal R) (n : ℕ) {S T : Set R.space} (e : S = T) :
    (TopCat.Sheaf.pushforward CommRingCat (sameCenter (R:=R) e)).obj (sheaf J n S) ≅
      sheaf J n T := by
  subst T
  exact Iso.refl _

/-- The actual finite complex subspaces of III.2.36, carried back to
the common topological support, are the terms of the limit diagram. -/
def onSupport (J : DefiningIdeal R) (n : ℕ) :
    (TopCat.Sheaf.pushforward CommRingCat (sameCenter (R:=R) (thick_support J n))).obj
      (thick J n).sheaf ≅ sheaf J n J.support :=
  (TopCat.Sheaf.pushforward CommRingCat _).mapIso (quotientSheaf J n).symm ≪≫
    transport J n (thick_support J n)

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
