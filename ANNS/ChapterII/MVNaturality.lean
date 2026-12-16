module

public import ANNS.ChapterII.MayerVietorisSequence

/-! # ANNS II.3.67. Cochain maps induce morphisms of the long exact sequence -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MayerVietoris
open SheafModules

open HomologicalComplex
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {U V : Opens X} {K L : CochainComplex (SheafOfModules.{u} R) ℕ} (φ : K ⟶ L)

abbrev onOpenMap (U : Opens X) : onOpen R K U ⟶ onOpen R L U :=
  ((sections R U).mapHomologicalComplex _).map φ

theorem res_natural (i : V ≤ U) :
    onOpenMap R φ U ≫ restrictComplex R L i =
      restrictComplex R K i ≫ onOpenMap R φ V :=
  ((restriction R i).mapHomologicalComplex _).naturality φ

def mvMap (U V : Opens X) : mv R K U V ⟶ mv R L U V where
  τ₁ := onOpenMap R φ ⊤
  τ₂ := biprod.map (onOpenMap R φ U) (onOpenMap R φ V)
  τ₃ := onOpenMap R φ (U ⊓ V)
  comm₁₂ := by
    apply biprod.hom_ext
    · simp [mv,signed,res_natural]
    · simp [mv,signed,res_natural]
  comm₂₃ := by
    apply biprod.hom_ext'
    · simp [mv,signed,res_natural]
    · simp [mv,signed,res_natural]

abbrev Hmap (U : Opens X) (q : ℕ) : H R K U q ⟶ H R L U q := homologyMap (onOpenMap R φ U) q

theorem Hres_natural (i : V ≤ U) (q : ℕ) :
    Hmap R φ U q ≫ homologyMap (restrictComplex R L i) q =
      homologyMap (restrictComplex R K i) q ≫ Hmap R φ V q := by
  unfold Hmap
  rw [← homologyMap_comp,← homologyMap_comp,res_natural]

theorem connecting_natural (h : U ⊔ V = ⊤) (hf : ∀ i, IsFlabby R (K.X i))
    (hg : ∀ i, IsFlabby R (L.X i)) (q : ℕ) :
    connecting R K h hf q ≫ Hmap R φ ⊤ (q+1) =
      Hmap R φ (U ⊓ V) q ≫ connecting R L h hg q :=
  HomologySequence.δ_naturality (mvMap R φ U V) (mv_shortExact R K h hf)
    (mv_shortExact R L h hg) q (q+1) rfl

end MayerVietoris

end ANNS.ChapterII
