module

public import Oka.ClosedQuotientProjection

/-! Compatibility of the stalk comparison with the actual map of ring sheaves along the inclusion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}

abbrev stalkMap (p : E) : stalk S p.val →+* stalk (sheaf D F E) p :=
  (TopCat.Presheaf.stalkPushforward RingCat (Restriction.inclusion E)
    (sheaf D F E).obj p).hom.comp
    ((TopCat.Presheaf.stalkFunctor RingCat.{0} (X := TopCat.of Y) p.val).map
      (projection D F E).hom).hom

theorem stalkMap_germ (hp : p.val ∈ U) (s : Coeff S U) :
    stalkMap D F p (germ S hp s) = germ (sheaf D F E)
      (show p ∈ Restriction.cut E U from hp) (project D F E U s) := by
  have e := TopCat.Presheaf.stalkFunctor_map_germ_apply U p.val hp (projection D F E).hom s
  exact (congrArg (TopCat.Presheaf.stalkPushforward RingCat (Restriction.inclusion E)
    (sheaf D F E).obj p).hom e).trans (TopCat.Presheaf.stalkPushforward_germ_apply
      RingCat (Restriction.inclusion E) (sheaf D F E).obj U p hp _)

theorem stalkMap_surjective (p : E) : Function.Surjective (stalkMap D F p) := by
  intro x
  obtain ⟨P,_,hp,a,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens E) from trivial)
  obtain ⟨V,hv,_,j,s,e⟩ := local_project D F a hp (show p.val ∈ (⊤ : Opens Y) from trivial)
  exact ⟨germ S hv s,by rw [stalkMap_germ,← e,StalkRing.restrict]⟩

theorem stalkEquiv_map (h : OpenMembership F) (p : E) (s : stalk S p.val) :
    stalkEquiv D F h p (stalkMap D F p s) = mk D F p.val s := by
  obtain ⟨U,_,hp,a,rfl⟩ := StalkRing.repr s (show p.val ∈ (⊤ : Opens Y) from trivial)
  rw [stalkMap_germ,stalkEquiv_germ]
  rfl

theorem stalkMap_kernel (h : OpenMembership F) (p : E) :
    RingHom.ker (stalkMap D F p) = F p.val := by
  ext s
  rw [RingHom.mem_ker,← (stalkEquiv D F h p).injective.eq_iff,stalkEquiv_map,map_zero,mk_eq_zero]
end Oka.Grauert.ClosedQuotient
