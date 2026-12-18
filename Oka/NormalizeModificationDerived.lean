module

public import Oka.NormalizeDerivedFactor
public import Oka.NormalizeModificationLift
public import Oka.NormalizeMinimalEquiv

/-! Splitting the derived direct image of a normal modification over the normalization branches. -/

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
variable (h : IsModification u) (n : Normal B)

open ComplexStalk StalkModule

namespace IsModification

variable (M : SheafOfModules.{0} B.R) (m : ℕ)

def derived :
    push (projectionMap A).ringMap (Grauert.imageModule (h.toNormalizationMap n) m M) ≅
      Grauert.imageModule u m M :=
  derivedFactor u (h.toNormalizationMap n) (projectionMap A) (h.over n)
    (finite_over h.target) M m

/-- The summands are indexed by the actual normalization points over p.
The scalar on the w-th factor acts through branchMap w. -/
def stalks (p : X) :
    let _ := structureAt h.target.scalars (Grauert.imageModule u m M) p
    let _ := FibreStalk.productModule (projectionMap A).ringMap (atlas h.target).scalars
      (Grauert.imageModule (h.toNormalizationMap n) m M) p
    G h.target.scalars (Grauert.imageModule u m M) p ≃ₗ[baseStalk A p]
      (∀ w : Points A p, G (atlas h.target).scalars
        (Grauert.imageModule (h.toNormalizationMap n) m M) w.val) :=
  (FibreStalk.linearVia h.target.scalars p (h.derived n M m).symm).trans
    (FibreStalk.linear (projectionMap A).ringMap h.target.scalars (atlas h.target).scalars _
      ((projectionMap A).scalars _ _) (finite_over h.target) p)

theorem support :
    moduleSupport (Grauert.imageModule u m M) =
      projection A '' moduleSupport (Grauert.imageModule (h.toNormalizationMap n) m M) := by
  rw [← Locality.support_iso (h.derived n M m)]
  exact FibreStalk.support _ h.target.scalars _ (finite_over h.target)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem coherent (k : Coherent B.R M) :
    Coherent (functions A).R (Grauert.imageModule (h.toNormalizationMap n) m M) := by
  have := second h.target
  exact proper_coherent (h.toNormalizationMap n) h.source (atlas h.target) (h.lifted n).proper k m

end IsModification
end Oka.Grauert.Normalize
