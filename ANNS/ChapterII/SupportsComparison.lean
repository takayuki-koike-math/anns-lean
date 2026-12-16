module

public import ANNS.ChapterII.LocalSectionsSequence

/-! # ANNS II.3.71. Comparison of the supported complex with derived sections -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace LocalSequence

open MayerVietoris HomologicalComplex

variable (S : Supports X) {F G : SheafOfModules.{u} R}
    (I : InjectiveResolution F) (J : InjectiveResolution G)

abbrev supportGroups (n : ℕ) := cohomologyWithSupports R S n ⋙ underlying R ⊤

abbrev asModule :=
  ((gamma R S).mapHomologicalComplex _).obj I.cocomplex

def compare (n : ℕ) :
    (supportGroups R S n).obj F ≅ (supportedComplex R S I.cocomplex).homology n :=
  (underlying R ⊤).mapIso (supports_resolution R S I n) ≪≫
    (((asModule R S I).sc n).mapHomologyIso (underlying R ⊤)).symm

theorem compare_natural (f : F ⟶ G) (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    (supportGroups R S n).map f ≫ (compare R S J n).hom =
      (compare R S I n).hom ≫ homologyMap (((supportedAb R S).mapHomologicalComplex _).map φ) n := by
  let T := gamma R S
  let D := underlying R ⊤
  let ψ := (T.mapHomologicalComplex _).map φ
  have he := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map ψ) D
  have hn := congrArg D.map (InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ T n)
  rw [D.map_comp,D.map_comp] at hn
  unfold compare
  simp only [Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ k ≫ (((asModule R S J).sc n).mapHomologyIso D).inv) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k ↦ D.map (I.isoRightDerivedObj T n).hom ≫ k)
        he).trans (Category.assoc _ _ _).symm)))


def seqMap (U : Opens X) (φ : I.cocomplex ⟶ J.cocomplex) :
    seq R U I.cocomplex ⟶ seq R U J.cocomplex where
  τ₁ := ((supportedAb R (off U)).mapHomologicalComplex _).map φ
  τ₂ := onOpenMap R φ ⊤
  τ₃ := onOpenMap R φ U
  comm₁₂ := ((inclusion R (off U)).mapHomologicalComplex _).naturality φ
  comm₂₃ := res_natural R φ _

end LocalSequence

end SheafModules

end ANNS.ChapterII
