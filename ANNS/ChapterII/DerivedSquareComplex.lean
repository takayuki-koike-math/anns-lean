module

public import ANNS.ChapterII.ResolutionSignInjective

/-! # ANNS II.3.49, II.3.74. Cochain comparison for a commuting square of functors. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]
variable (A : C ⥤ B) [A.Additive]
    (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ E} [G.Additive]
    (α : F ≅ A ⋙ G ⋙ P) {K L : CochainComplex C ℕ}

/-- Apply the vertical functor to the comparison on the lower side. -/
def transport (K : CochainComplex C ℕ) (q : ℕ) :
    (applied F K).homology q ≅ P.obj ((applied G (applied A K)).homology q) :=
  homologyMapIso ((NatIso.mapHomologicalComplex α _).app K) q ≪≫
    ((applied G (applied A K)).sc q).mapHomologyIso P

theorem transport_natural (φ : K ⟶ L) (q : ℕ) :
    homologyMap (appliedMap F φ) q ≫ (transport A P α L q).hom =
      (transport A P α K q).hom ≫
        P.map (homologyMap (appliedMap G (appliedMap A φ)) q) := by
  let β := NatIso.mapHomologicalComplex α (ComplexShape.up ℕ)
  let ψ := appliedMap G (appliedMap A φ)
  have h₁ : homologyMap (appliedMap F φ) q ≫ homologyMap (β.hom.app L) q =
      homologyMap (β.hom.app K) q ≫ homologyMap (appliedMap P ψ) q := by
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun x ↦ homologyMap x q) (β.hom.naturality φ)
  have h₂ : homologyMap (appliedMap P ψ) q ≫
      (((applied G (applied A L)).sc q).mapHomologyIso P).hom =
      (((applied G (applied A K)).sc q).mapHomologyIso P).hom ≫ P.map (homologyMap ψ q) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ q).map ψ) P
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ (((applied G (applied A L)).sc q).mapHomologyIso P).hom) h₁).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f ↦ homologyMap (β.hom.app K) q ≫ f) h₂).trans
          (Category.assoc _ _ _).symm)))

end ANNS.ChapterII.DerivedSquare
