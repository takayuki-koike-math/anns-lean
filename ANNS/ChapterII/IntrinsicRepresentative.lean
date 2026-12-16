module

public import ANNS.ChapterII.IntrinsicSigned

/-! # ANNS II.3.74. Formula on the actual compact sections of the two subspaces. -/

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

abbrev globalComplex (K : CochainComplex (SheafOfModules.{u} R) ℕ) :=
  applied (gamma R (Supports.compact X)) K

theorem boundary_lift (h : U ⊔ V = ⊤) (q : ℕ) (c : (globalComplex R K).X q)
    (hc : (globalComplex R K).d q (q+1) c = 0)
    (x : (localComplex R U K).X q) (y : (localComplex R V K).X q)
    (e : (wholeExtension R K U).f q x - (wholeExtension R K V).f q y = c) :
    ∃ (z : (localComplex R (U ⊓ V) K).X (q+1))
      (hz : (localComplex R (U ⊓ V) K).d (q+1) (q+2) z = 0),
      (localExtension R K (inf_le_left : U ⊓ V ≤ U)).f (q+1) z =
        (localComplex R U K).d q (q+1) x ∧
      (localExtension R K (inf_le_right : U ⊓ V ≤ V)).f (q+1) z =
        (localComplex R V K).d q (q+1) y ∧
      moduleConnecting R F h q ((wholeFine R k q).inv (Elements.classOf _ q c hc)) =
        (localFine R k (U ⊓ V) (q+1)).inv (Elements.classOf _ (q+1) z hz) := by
  obtain ⟨z,hz,hu,hv,hd⟩ :=
    Elements.boundary (localExtension R K (inf_le_left : U ⊓ V ≤ U))
      (localExtension R K (inf_le_right : U ⊓ V ≤ V))
      (wholeExtension R K U) (wholeExtension R K V)
      ((extend_commute R K _).trans (extend_commute R K _).symm)
      (local_short R h k.fine) q c hc x y e
  refine ⟨z,hz,hu,hv,?_⟩
  rw [← ConcreteCategory.comp_apply,local_boundary_fine,ConcreteCategory.comp_apply]
  exact congrArg ((localFine R k (U ⊓ V) (q+1)).inv) hd

omit [LocallyCompactSpace X] [ParacompactSpace X] in
theorem split_sections (h : U ⊔ V = ⊤) (q : ℕ)
    (c : (globalComplex R K).X q) (hf : IsFine R (K.X q)) :
    ∃ (a b : K.X q ⟶ K.X q)
      (x : (localComplex R U K).X q) (y : (localComplex R V K).X q),
      endSupport R (K.X q) a ⊆ U ∧ endSupport R (K.X q) b ⊆ V ∧
      ((wholeExtension R K U).f q x).val = a.val.app (op ⊤) c.val ∧
      ((wholeExtension R K V).f q y).val = -b.val.app (op ⊤) c.val ∧
      (wholeExtension R K U).f q x - (wholeExtension R K V).f q y = c := by
  let t : CS R (K.X q) ⊤ := ⟨c.val,c.property,fun _ _ ↦ trivial⟩
  obtain ⟨a,b,u,v,ha,hb,hu,hv,he⟩ := fine_lifts R (K.X q) h hf t
  have hx (W : Opens X) (s : CS R (K.X q) W) :
      ((wholeExtension R K W).f q ((complexes R W K).hom.f q s)).val = s.val :=
    congrArg (fun y : CS R (K.X q) W ↦ y.val) (ConcreteCategory.congr_hom
      ((restrictIso R W).hom_inv_id_app (K.X q)) s)
  refine ⟨a,b,(complexes R U K).hom.f q u,(complexes R V K).hom.f q v,ha,hb,
    (hx U u).trans hu,(hx V v).trans hv,?_⟩
  apply Subtype.ext
  exact (congrArg₂ (· - ·) (hx U u) (hx V v)).trans he

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
