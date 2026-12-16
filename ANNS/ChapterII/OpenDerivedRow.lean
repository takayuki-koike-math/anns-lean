module

public import ANNS.ChapterII.OpenDerivedForget

/-! # ANNS II.3.61, II.3.67. The ordinary Mayer–Vietoris row in modules over the ambient ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.OpenDerived

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open CompactMV.Intrinsic (onOpen onRing ambient_top ambient onOpen_flabby)
open MayerVietoris (underlying res)
open HomologicalComplex ResolutionCycles ResolutionSign
attribute [local instance] ANNS.ChapterII.sections_additive
variable (F : SheafOfModules.{u} R) {U V T : Opens X}

open MayerVietoris (mv signed signed_map resolution_flabby mv_shortExact)
open DerivedSquare (classIso)
variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

theorem resMap_comp (i : V ≤ U) (j : T ≤ V) :
    resMap R K i ≫ resMap R K j = resMap R K (j.trans i) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact congrArg (fun f ↦ NatTrans.app f (K.X n)) (restriction_comp R i j)

def moduleRow (U V : Opens X) :=
  signed (resMap R K (le_top : U ≤ ⊤)) (resMap R K (le_top : V ≤ ⊤))
    (resMap R K (inf_le_left : U ⊓ V ≤ U)) (resMap R K (inf_le_right : U ⊓ V ≤ V))
    (by rw [resMap_comp,resMap_comp])

def rowIso (U V : Opens X) :
    (moduleRow R K U V).map ((underlying R ⊤).mapHomologicalComplex _) ≅ mv R K U V :=
  signed_map ((underlying R ⊤).mapHomologicalComplex _)
    (resMap R K (le_top : U ≤ ⊤)) (resMap R K (le_top : V ≤ ⊤))
    (resMap R K (inf_le_left : U ⊓ V ≤ U)) (resMap R K (inf_le_right : U ⊓ V ≤ V))
    (by rw [resMap_comp,resMap_comp])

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
      (asComplex R ⊤ K) (q+1)).hom =
    (DerivedSquare.classIso (underlying R ⊤) (asComplex R (U ⊓ V) K) q).hom ≫
      (underlying R ⊤).map ((module_short R K h).δ q (q+1) rfl) := by
  let s := module_short R K h
  have he := HomologySequence.δ_naturality (rowIso R K U V).hom
    (DerivedSquare.map_short (underlying R ⊤) s) h q (q+1) rfl
  change _ ≫ homologyMap (𝟙 _) (q+1) = homologyMap (𝟙 _) q ≫ _ at he
  rw [homologyMap_id,homologyMap_id,Category.comp_id,Category.id_comp] at he
  rw [← he]
  exact DerivedSquare.map_boundary _ _ _

end ANNS.ChapterII.SheafModules.OpenDerived
