module

public import ANNS.ChapterII.IntrinsicFineExtension

/-! # ANNS II.3.74. Compute the linear boundary on an arbitrary ambient fine resolution. -/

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

open MayerVietoris (signed signed_map resolution_flabby)
open ResolutionCycles ResolutionSign
attribute [local instance] lemma_3_69
variable {F : SheafOfModules.{u} R} {U V T : Opens X}
    {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    [LocallyCompactSpace X] [ParacompactSpace X]
    (k : FineResolution R a)

abbrev onMap (φ : K ⟶ L) (U : Opens X) := appliedMap (gamma R (withinOpen U)) φ

omit [LocallyCompactSpace X] [ParacompactSpace X] in
theorem map_comm (φ : K ⟶ L) (i : U ≤ V) :
    onMap R φ U ≫ moduleMap R L i =
      moduleMap R K i ≫ onMap R φ V :=
  ((enlargeSupport R (inclusion_sets i)).mapHomologicalComplex _).naturality φ

def rowMap (φ : K ⟶ L) (U V : Opens X) : moduleRow R K U V ⟶ moduleRow R L U V where
  τ₁ := onMap R φ (U ⊓ V)
  τ₂ := biprod.map (onMap R φ U) (onMap R φ V)
  τ₃ := onMap R φ ⊤
  comm₁₂ := by
    apply biprod.hom_ext <;> simp only [moduleRow,signed,Category.assoc,
      biprod.lift_fst,biprod.lift_snd,biprod.map_fst,biprod.map_snd,biprod.lift_fst_assoc,
      biprod.lift_snd_assoc,map_comm]
  comm₂₃ := by
    apply biprod.hom_ext' <;> simp [moduleRow,signed,map_comm]

theorem fine_lift (W : Opens X) (q : ℕ) :
    (ambientFine R k W q).hom ≫ homologyMap (onMap R (lift R k) W) q =
      (supports_resolution R (withinOpen W) (injectiveResolution F) q).hom :=
  canonical_lift _ (acyclic_on R k W) _ _ (CompactMV.lift_exists R k).choose_spec q

theorem fine_ambient_boundary (h : U ⊔ V = ⊤) (q : ℕ) :
    ambientBoundary R F h q ≫ (ambientFine R k (U ⊓ V) (q+1)).hom =
      (ambientFine R k ⊤ q).hom ≫ (module_short R K (fine_shortExact R K h k.fine)).δ
        q (q+1) rfl := by
  let I := injectiveResolution F
  let s := module_short R I.cocomplex (mv_shortExact R I.cocomplex h (resolution_flabby R I))
  let t := module_short R K (fine_shortExact R K h k.fine)
  have e : t.δ q (q+1) rfl ≫ homologyMap (onMap R (lift R k) (U ⊓ V)) (q+1) =
      homologyMap (onMap R (lift R k) ⊤) q ≫ s.δ q (q+1) rfl :=
    HomologySequence.δ_naturality (rowMap R (lift R k) U V) t s q (q+1) rfl
  have h₁ := fine_lift R k (U ⊓ V) (q+1)
  have : IsIso (homologyMap (onMap R (lift R k) (U ⊓ V)) (q+1)) := by
    have : IsIso ((ambientFine R k (U ⊓ V) (q+1)).hom ≫
        homologyMap (onMap R (lift R k) (U ⊓ V)) (q+1)) := by rw [h₁]; infer_instance
    exact IsIso.of_isIso_comp_left (ambientFine R k (U ⊓ V) (q+1)).hom _
  rw [← cancel_mono (homologyMap (onMap R (lift R k) (U ⊓ V)) (q+1)),Category.assoc,h₁,
    Category.assoc (ambientFine R k ⊤ q).hom,e,← Category.assoc (ambientFine R k ⊤ q).hom,
    fine_lift]
  simp only [ambientBoundary,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
