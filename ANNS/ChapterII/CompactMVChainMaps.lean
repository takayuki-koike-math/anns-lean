module

public import ANNS.ChapterII.CompactMVSequence

/-! # ANNS II.3.74. Extension by zero commutes with cochain maps -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open HomologicalComplex
open MayerVietoris (signed signed_map signed_shortExact_of_pair resolution_flabby liftMap)

variable [T2Space X] {U V W : Opens X}

variable {K L : CochainComplex (SheafOfModules.{u} R) ℕ} (φ : K ⟶ L)

abbrev onOpenMap (U : Opens X) : onOpen R K U ⟶ onOpen R L U :=
  ((sections R U).mapHomologicalComplex _).map φ

theorem extension_natural (i : U ≤ V) :
    onOpenMap R φ U ≫ extendComplex R L i =
      extendComplex R K i ≫ onOpenMap R φ V :=
  ((extension R i).mapHomologicalComplex _).naturality φ

def mvMap (U V : Opens X) : mv R K U V ⟶ mv R L U V where
  τ₁ := onOpenMap R φ (U ⊓ V)
  τ₂ := biprod.map (onOpenMap R φ U) (onOpenMap R φ V)
  τ₃ := onOpenMap R φ ⊤
  comm₁₂ := by
    apply biprod.hom_ext
    · simp [mv,signed,extension_natural]
    · simp [mv,signed,extension_natural]
  comm₂₃ := by
    apply biprod.hom_ext'
    · simp [mv,signed,extension_natural]
    · simp [mv,signed,extension_natural]

abbrev Hmap (U : Opens X) (q : ℕ) : H R K U q ⟶ H R L U q := homologyMap (onOpenMap R φ U) q

theorem Hextension_natural (i : U ≤ V) (q : ℕ) :
    Hmap R φ U q ≫ homologyMap (extendComplex R L i) q =
      homologyMap (extendComplex R K i) q ≫ Hmap R φ V q := by
  unfold Hmap
  rw [← homologyMap_comp,← homologyMap_comp,extension_natural]

theorem connecting_natural [LocallyCompactSpace X] (h : U ⊔ V = ⊤) (hf : ∀ i, IsFlabby R (K.X i))
    (hg : ∀ i, IsFlabby R (L.X i)) (q : ℕ) :
    connecting R K h hf q ≫ Hmap R φ (U ⊓ V) (q+1) =
      Hmap R φ ⊤ q ≫ connecting R L h hg q :=
  HomologySequence.δ_naturality (mvMap R φ U V) (mv_shortExact R K h hf)
    (mv_shortExact R L h hg) q (q+1) rfl

end CompactMV

end SheafModules

end ANNS.ChapterII
