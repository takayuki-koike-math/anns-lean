module

public import Oka.RestrictionRing

/-! The stalk map to the reduced subspace is surjective. Its formula for representatives also fixes the scalar action on restricted modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

theorem lift_scalar (a : Coeff (B.induced E).R P) (hp : p ∈ P) :
    ∃ (U : Opens Y) (_ : p.val ∈ U) (s : Coeff S U) (Q : Opens E)
      (i : Q ≤ P) (j : Q ≤ cut E U), p ∈ Q ∧
        ρ (B.induced E).R i a = ρ (B.induced E).R j (scalar D E U s) := by
  obtain ⟨L,l,hl,V,k,b,e⟩ := Induced.rep (A := B) (S := E) a p hp
  obtain ⟨U,u,t,s,d⟩ := D.onto b p.val (k ⟨p,hl⟩)
  refine ⟨U,t,s,L ⊓ cut E U,inf_le_left.trans l,inf_le_right,⟨hl,t⟩,?_⟩
  apply (B.induced E).ext
  intro x
  change D.map U s = ρ B.R u b at d
  rw [(B.induced E).res,(B.induced E).res,scalar_eval,d,B.res]
  exact (e ⟨x.val,x.property.1⟩).symm

abbrev toStalk (p : E) : stalk S p.val →+* stalk (B.induced E).R p :=
  (TopCat.Presheaf.stalkPushforward RingCat (inclusion E)
    (B.induced E).R.obj p).hom.comp
    ((TopCat.Presheaf.stalkFunctor RingCat.{0} (X := TopCat.of Y) p.val).map (map D E).hom).hom

theorem toStalk_germ (hp : p.val ∈ U) (s : Coeff S U) :
    toStalk D p (germ S hp s) = germ (B.induced E).R
      (show p ∈ cut E U from hp) (scalar D E U s) := by
  have e := TopCat.Presheaf.stalkFunctor_map_germ_apply U p.val hp (map D E).hom s
  exact (congrArg (TopCat.Presheaf.stalkPushforward RingCat (inclusion E)
    (B.induced E).R.obj p).hom e).trans (TopCat.Presheaf.stalkPushforward_germ_apply
      RingCat (inclusion E) (B.induced E).R.obj U p hp _)

theorem onto (p : E) : Function.Surjective (toStalk D p) := by
  intro x
  obtain ⟨P,_,hp,a,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens E) from trivial)
  obtain ⟨U,h,s,Q,i,j,hq,e⟩ := lift_scalar D a hp
  exact ⟨germ S h s,by
    rw [toStalk_germ,← StalkRing.restrict _ j hq,← e,StalkRing.restrict]⟩
end Oka.Grauert.Restriction
