module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import ANNSUedaBridge.FormalCylinderCompatible
public import ANNSUedaBridge.FormalCylinderSheaf
public import ANNSUedaBridge.FormalCylinderStages
public import ANNSUedaBridge.FiniteJetCenter
public import ANNSUedaBridge.FiniteJetLimit

/-! # ANNS IV.2.10. The sheaf of power series as a limit of analytic thickenings -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

open ANNS.FormalPowerSeries
variable {m n : ℕ}

open CategoryTheory.Limits

abbrev push (U : Opens (E d)) (r : ℕ) :=
  TopCat.Sheaf.pushforward CommRingCat (projection U r)

/-- The inverse system of structure sheaves on the common base U. -/
abbrev system (U : Opens (E d)) (r : ℕ) :=
  JetStage.diagram (equations U r) (equations U r).support ⋙ push U r

/-- At each order this is the structure sheaf of the analytic subspace,
pushed along the identification of its support with U. -/
def finiteSheaf (U : Opens (E d)) (r n : ℕ) :
    (push U r).obj ((TopCat.Sheaf.pushforward CommRingCat
      (JetStage.sameCenter (R:=ambient U r) (JetStage.thick_support (equations U r) n))).obj
        (orderSpace U r n).space.sheaf) ≅ (system U r).obj (op n) :=
  (push U r).mapIso (JetStage.onSupport (equations U r) n)

def cone (U : Opens (E d)) (r : ℕ) : Cone (system U r) :=
  ((push U r).mapCone (JetStage.cone (equations U r) (equations U r).support)).extend
    (sheafIso U r).hom

theorem cone_projection (s : Series V r) (n : ℕ) :
    ((cone U r).π.app (op n)).hom.app (op V) s = projectionJet V r n s := rfl

def push_limit {Y Z : TopCat.{0}} (j : Y ⟶ Z)
    {F : ℕᵒᵖ ⥤ Y.Sheaf CommRingCat.{0}} {c : Cone F} (lc : IsLimit c)
    {S : Z.Sheaf CommRingCat.{0}} (e : S ≅ (TopCat.Sheaf.pushforward CommRingCat j).obj c.pt) :
    IsLimit (((TopCat.Sheaf.pushforward CommRingCat j).mapCone c).extend e.hom) :=
  letI : PreservesLimits (TopCat.Sheaf.pushforward CommRingCat j) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat j).rightAdjoint_preservesLimits
  IsLimit.extendIso e.hom (isLimitOfPreserves (TopCat.Sheaf.pushforward CommRingCat j) lc)

def isLimit (U : Opens (E d)) (r : ℕ) : IsLimit (cone U r) :=
  push_limit (projection U r) (JetStage.isLimit (equations U r) (equations U r).support)
    (sheafIso U r)

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
