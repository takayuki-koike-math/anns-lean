module

public import ANNS.ChapterII.IntrinsicUnique

/-! # ANNS II.3.74. A Mayer–Vietoris short exact sequence of complexes over the ambient ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

open MayerVietoris (signed signed_map resolution_flabby)
open ResolutionCycles
variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

abbrev supportedModule (U : Opens X) := applied (gamma R (withinOpen U)) K

def moduleMap (i : U ≤ V) : supportedModule R K U ⟶ supportedModule R K V :=
  DerivedChange.cochain (enlargeSupport R (inclusion_sets i)) K

def moduleRow (U V : Opens X) :=
  signed (moduleMap R K (inf_le_left : U ⊓ V ≤ U))
    (moduleMap R K (inf_le_right : U ⊓ V ≤ V))
    (moduleMap R K (le_top : U ≤ ⊤)) (moduleMap R K (le_top : V ≤ ⊤)) rfl

def rowIso (U V : Opens X) :
    (moduleRow R K U V).map ((underlying R ⊤).mapHomologicalComplex _) ≅ mv R K U V :=
  signed_map ((underlying R ⊤).mapHomologicalComplex _)
    (moduleMap R K (inf_le_left : U ⊓ V ≤ U))
    (moduleMap R K (inf_le_right : U ⊓ V ≤ V))
    (moduleMap R K (le_top : U ≤ ⊤)) (moduleMap R K (le_top : V ≤ ⊤)) rfl

theorem module_short (h : (mv R K U V).ShortExact) : (moduleRow R K U V).ShortExact := by
  have he := (ShortComplex.shortExact_iff_of_iso (rowIso R K U V)).mpr h
  apply shortExact_of_degreewise_shortExact
  intro i
  let T := (moduleRow R K U V).map (eval _ _ i)
  let P := underlying R ⊤
  have hm : (T.map P).ShortExact := he.map_of_exact (eval _ _ i)
  have h₁ : Mono (P.map T.f) := hm.mono_f
  have h₂ : Epi (P.map T.g) := hm.epi_g
  exact ShortComplex.ShortExact.mk' ((T.exact_map_iff_of_faithful P).mp hm.exact)
    ((ModuleCat.mono_iff_injective T.f).mpr ((AddCommGrpCat.mono_iff_injective _).mp h₁))
    ((ModuleCat.epi_iff_surjective T.g).mpr ((AddCommGrpCat.epi_iff_surjective _).mp h₂))

theorem forget_module_δ (h : (mv R K U V).ShortExact) (q : ℕ) :
    h.δ q (q+1) rfl ≫ (DerivedSquare.classIso (underlying R ⊤)
      (supportedModule R K (U ⊓ V)) (q+1)).hom =
    (DerivedSquare.classIso (underlying R ⊤) (supportedModule R K ⊤) q).hom ≫
      (underlying R ⊤).map ((module_short R K h).δ q (q+1) rfl) := by
  let s := module_short R K h
  have he := HomologySequence.δ_naturality (rowIso R K U V).hom
    (DerivedSquare.map_short (underlying R ⊤) s) h q (q+1) rfl
  change _ ≫ homologyMap (𝟙 _) (q+1) = homologyMap (𝟙 _) q ≫ _ at he
  rw [homologyMap_id,homologyMap_id,Category.comp_id,Category.id_comp] at he
  rw [← he]
  exact DerivedSquare.map_boundary _ _ _

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
