module

public import ANNSUedaBridge.FormalSpaceLimit

/-! # ANNS IV.2.18. The germ of a section of the quotient sheaf equals its value in the analytic quotient ring -/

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
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

variable (J)

variable (n : ℕ)

open TopCat.Presheaf

theorem finite_germ (q : (thick J n).base) {W : Opens (thick J n).base} (h : q ∈ W)
    (t : JetStage.Sec J n W) :
    (thick J n).presheaf.germ W q h (quotientSections J n W t) =
      (thick J n).stalkQuotient q (coincide J n q (t.val ⟨q,h⟩)) := by
  obtain ⟨x,e⟩ := Ideal.Quotient.mk_surjective (t.val ⟨q,h⟩)
  obtain ⟨B,b,s,rfl⟩ := R.space.presheaf.exists_germ_eq x
  let L := (thick J n).pre B
  let r : JetStage.Sec J n L := fromOpen J n (fun p => p.property) s
  let F := JetStage.presheaf J n (thick J n).support
  have w : F.germ W q h t = F.germ L q b r :=
    (stalkEquiv J n q).injective
      ((value_germ J n q h t).trans (e.symm.trans (value_germ J n q b r).symm))
  let f := (stalkFunctor (X:=(thick J n).base) CommRingCat q).map (quotientPresheaf J n).hom
  refine (stalkFunctor_map_germ_apply W q h (quotientPresheaf J n).hom t).symm.trans ?_
  refine (congrArg f w).trans ?_
  refine (stalkFunctor_map_germ_apply L q b (quotientPresheaf J n).hom r).trans ?_
  rw [← e]
  exact ((thick J n).germRestrict_apply q b s).symm

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
