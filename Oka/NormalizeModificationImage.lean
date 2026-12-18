module

public import Oka.NormalizeImageFactor
public import Oka.NormalizeModificationLift
public import Oka.NormalizeWeakCoherence

/-! The direct image of the structure sheaf for any normal modification is the normalization algebra. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u) (n : Normal B)

namespace IsModification

/-- Isomorphism of sheaves of rings, not merely the underlying modules. -/
def ringImage : imageRing A ≅ directRing j B.R := by
  have := h.lifted_iso n
  have : IsIso (carryRing (h.toNormalizationMap n) (projection A) (h.over n)) := by
    unfold carryRing
    infer_instance
  exact asIso (carryRing (h.toNormalizationMap n) (projection A) (h.over n))

theorem ringImage_comm : (projectionMap A).ringMap ≫ (h.ringImage n).hom = u.ringMap :=
  carryRing_comm u _ _ (h.over n)

def moduleImage :
    imageModule A ≅ push u.ringMap (SheafOfModules.unit B.R) := by
  have := second h.target
  have := (h.lifted n).unit_iso (normal h.target)
  have : IsIso (carryUnit u (h.toNormalizationMap n) (projectionMap A) (h.over n)) := by
    unfold carryUnit
    infer_instance
  exact asIso (carryUnit u (h.toNormalizationMap n) (projectionMap A) (h.over n))

theorem moduleImage_comm : unitMap A ≫ (h.moduleImage n).hom = pullUnit u :=
  carryUnit_comm u _ _ (h.over n)

/-- Direct image on arbitrary open sets, identified with the weakly
holomorphic functions of the original space. -/
def weakRingImage : directRing j B.R ≅ weakSheaf h.target :=
  (h.ringImage n).symm ≪≫ sheafEquiv h.target

def weakModuleImage :
    push u.ringMap (SheafOfModules.unit B.R) ≅ weakModule h.target :=
  (h.moduleImage n).symm ≪≫ moduleEquiv h.target

end IsModification
end Oka.Grauert.Normalize
