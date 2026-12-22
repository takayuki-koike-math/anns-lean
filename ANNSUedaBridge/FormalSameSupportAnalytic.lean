module

public import ANNSUedaBridge.FormalSameSupportTransport

/-! # ANNS IV.2.23. The comparison on locally ringed spaces over the complex numbers -/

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
namespace FormalPrinciple.Change.FormalSpace.Support

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J D : DefiningIdeal R}
    {m n : ℕ}

variable (r : IsComplexSpace R) (hj : J.IsCoherent) (hd : D.IsCoherent)
    (e : J.support = D.support)

def underlying : (space J).toPresheafedSpace ≅ (space D).toPresheafedSpace :=
  PresheafedSpace.isoOfComponents (baseIso (R:=R) e)
    ((sheafToPresheaf _ CommRingCat).mapIso (comparison r hj hd e)).symm

def ringedIso : space J ≅ space D :=
  LocallyRingedSpace.isoOfSheafedSpaceIso (SheafedSpace.isoMk (underlying r hj hd e))

theorem ringedIso_base (p : J.base) :
    (ringedIso r hj hd e).hom.base p = sameCenter (R:=R) e p := rfl

theorem ringedIso_app (B : Opens R.space) (s : Sections R.space B) :
    (ringedIso r hj hd e).hom.c.app (op (D.pre B))
      (Model.restrictAnalytic D D.support B s) = Model.restrictAnalytic J J.support B s :=
  comparison_analytic r hj hd e B s

theorem compatible : LocRingSpC.Compatible (object J) (object D) (ringedIso r hj hd e).hom :=
  fun z => ringedIso_app r hj hd e ⊤ (R.scalar z)

def iso : object J ≅ object D :=
  LocRingSpC.isoOfCompatible (ringedIso r hj hd e) (compatible r hj hd e)

theorem iso_base (p : J.base) : D.j ((iso r hj hd e).hom.val.base p) = J.j p := rfl

end FormalPrinciple.Change.FormalSpace.Support
end
end ANNS.ChapterIV.JetTopology
