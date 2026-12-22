module

public import ANNSUedaBridge.FormalSpaceLimit
public import ANNS.ChapterIII.StalkCancellation

/-! # ANNS IV.2.18. Comparing morphisms by their analytic stalk maps over an equality of points -/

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


variable {S T : LocRingSpC} {I : DefiningIdeal S} {K : DefiningIdeal T}
  {f : R ⟶ S} {g : R ⟶ S}

theorem pull_heq (k : f.val.base x = g.val.base x)
    (t : pullAt (x:=x) f k = pullAt (x:=x) g rfl) :
    HEq (f.val.stalkMap x) (g.val.stalkMap x) := by
  suffices aux : ∀ (y : S.space) (e : f.val.base x = y)
      (r : S.space.presheaf.stalk y ⟶ R.space.presheaf.stalk x),
      pullAt f e = r.hom → HEq (f.val.stalkMap x) r from aux _ k _ t
  rintro _ rfl r w
  exact heq_of_eq (CommRingCat.hom_ext w)

theorem maps_equal (e : ∀ x, f.val.base x = g.val.base x)
    (h : ∀ x, pullAt (x:=x) f (e x) = pullAt (x:=x) g rfl) : f = g := by
  apply Subtype.ext
  apply ClosedEmbedding.ext _ _ (ConcreteCategory.hom_ext _ _ e)
  exact fun x => pull_heq (f:=f) (g:=g) (e x) (h x)

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
