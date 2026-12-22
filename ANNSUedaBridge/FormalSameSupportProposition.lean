module

public import ANNSUedaBridge.FormalSameSupportOver
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # ANNS IV.2.23. The canonical isomorphism in the category over the original complex space -/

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

/-- The original complex space as a formal complex space. -/
abbrev ambientObject : Intrinsic.FCS := Intrinsic.embed.obj (CpxSp.ofSpace R r)

abbrev inclusion : asFormal r hj ⟶ ambientObject r :=
  ObjectProperty.homMk (inclusionMap J)

/-- Proposition IV.2.23, with the equality over the original space
encoded in the slice category of formal complex spaces. -/
def proposition_2_23 : Over.mk (inclusion r hj) ≅ Over.mk (inclusion r hd) :=
  Over.isoMk (formalComparison r hj hd e)
    (Intrinsic.forgetful.map_injective (formalComparison_over r hj hd e))

theorem proposition_2_23_map :
    (proposition_2_23 r hj hd e).hom.left.hom = (iso r hj hd e).hom := rfl

theorem proposition_2_23_inv :
    (proposition_2_23 r hj hd e).inv.left.hom = (iso r hj hd e).inv := rfl

theorem proposition_2_23_analytic (B : Opens R.space) (s : Sections R.space B) :
    (proposition_2_23 r hj hd e).hom.left.hom.val.c.app (op (D.pre B))
      (Model.restrictAnalytic D D.support B s) = Model.restrictAnalytic J J.support B s :=
  ringedIso_app r hj hd e B s

end FormalPrinciple.Change.FormalSpace.Support
end
end ANNS.ChapterIV.JetTopology
