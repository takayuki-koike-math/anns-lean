module

public import ANNS.ChapterII.CechBaseConstant
public import ANNS.ChapterII.CechBaseComparison

/-! # ANNS II.3.79–81. The sheaf comparison is natural for the actual map on Ext, and homotopy invariant. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}


open TopologicalComparison
open TopologicalComparison.SingularEdge
variable (f : Y ⟶ X) {P Q : Type u} [AddCommGroup P] [AddCommGroup Q]


abbrev pullConstant (P : Type u) [AddCommGroup P] (n : ℕ) :=
  pullSheaf f (constant f P) n

theorem pullConstant_cover (hu : iSup U = ⊤) (x : Hc (GX X P) U n) :
    pullConstant f P n (kappa (GX X P) n hu x) =
      kappa (GX Y P) n (cover f hu) ((baseChange f U).onCover hu P n x) := by
  rw [pullConstant,pullSheaf_kappa,constant_cover f hu]

theorem pullConstant_global (x : Global (GX X P) n) :
    pullConstant f P n (globalMap (GX X P) n x) =
      globalMap (GX Y P) n (globalPull f P n x) := by
  rw [pullConstant,pullSheaf_global,pullGlobal_constant]

theorem pullConstant_coeff (φ : P →ₗ[ℤ] Q) (x : Hs (GX X P) n) :
    pullConstant f Q n (Sheaf.H.map (coefficient X φ) n x) =
      Sheaf.H.map (coefficient Y φ) n (pullConstant f P n x) :=
  pullSheaf_square _ _ _ _ _ (constant_square f φ) x

variable [T2Space X] [ParacompactSpace X]

theorem pullConstant_homotopy {f g : Y ⟶ X} (hY : LocallyContractibleSpace Y)
    (h : TopCat.Homotopy f g) (x : Hs (GX X P) n) [T2Space Y] [ParacompactSpace Y] :
    pullConstant f P n x = pullConstant g P n x := by
  obtain ⟨z,rfl⟩ := (global_bijective _ n).2 x
  rw [pullConstant_global,pullConstant_global,homotopy hY h]

variable [T2Space Y] [ParacompactSpace Y]
theorem sheafMap_pull (x : Hs (GX X P) n) :
    sheafMap Y P n (pullConstant f P n x) = ordinaryPull f P n (sheafMap X P n x) := by
  obtain ⟨z,rfl⟩ := (global_bijective _ n).2 x
  rw [pullConstant_global,sheafMap_global,sheafMap_global,SingularEdge.natural]

theorem sheaf_pull (hX : LocallyContractibleSpace X) (hY : LocallyContractibleSpace Y)
    (x : Hs (GX X P) n) :
    SingularEdge.sheaf hY P n (pullConstant f P n x) =
      ordinaryPull f P n (SingularEdge.sheaf hX P n x) := sheafMap_pull f x

theorem sheaf_tri (T : SimplicialStars.Triangulation X ι) (R : SimplicialStars.Triangulation Y κ)
    (x : Hs (GX X P) n) :
    proposition_3_81_sheaf R P n (pullConstant f P n x) =
      ordinaryPull f P n (proposition_3_81_sheaf T P n x) := by
  rw [← sheafMap_tri R,← sheafMap_tri T,sheafMap_pull]

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
