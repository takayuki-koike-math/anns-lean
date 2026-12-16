module

public import ANNS.ChapterII.OpenDerivedFineBoundary
public import ANNS.ChapterII.IntrinsicSigned

/-! # ANNS II.3.61, II.3.67. The positive sign for the common differential of the lifts. -/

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
variable {F : SheafOfModules.{u} R} {U V T : Opens X}

    {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (k : CompactMV.FineResolution R a)
open CompactMV (lift lift_exists)
open MayerVietoris (mv signed signed_map resolution_flabby mv_shortExact fine_shortExact)

open CompactMV.Intrinsic.Elements (classOf)

theorem boundary_lift (ht : Computes R k ⊤) (hi : Computes R k (U ⊓ V))
    (h : U ⊔ V = ⊤) (q : ℕ) (c : (asComplex R (U ⊓ V) K).X q)
    (hc : (asComplex R (U ⊓ V) K).d q (q+1) c = 0)
    (x : (asComplex R U K).X q) (y : (asComplex R V K).X q)
    (e : (resMap R K (inf_le_left : U ⊓ V ≤ U)).f q x - (resMap R K inf_le_right).f q y = c) :
    ∃ (z : (asComplex R ⊤ K).X (q+1)) (hz : (asComplex R ⊤ K).d (q+1) (q+2) z = 0),
      (resMap R K (le_top : U ≤ ⊤)).f (q+1) z = (asComplex R U K).d q (q+1) x ∧
      (resMap R K (le_top : V ≤ ⊤)).f (q+1) z = (asComplex R V K).d q (q+1) y ∧
      connecting R F h q ((localModel R k (U ⊓ V) hi q).inv (classOf _ q c hc)) =
        (wholeModel R k ht (q+1)).inv (classOf _ (q+1) z hz) := by
  obtain ⟨z,hz,hu,hv,hd⟩ :=
    CompactMV.Intrinsic.Elements.boundary (resMap R K (le_top : U ≤ ⊤))
      (resMap R K (le_top : V ≤ ⊤))
      (resMap R K (inf_le_left : U ⊓ V ≤ U)) (resMap R K (inf_le_right : U ⊓ V ≤ V))
      (by rw [resMap_comp,resMap_comp]) (module_short R K (fine_shortExact R K h k.fine))
      q c hc x y e
  refine ⟨z,hz,hu,hv,?_⟩
  rw [← ConcreteCategory.comp_apply,fine_boundary R k ht hi,ConcreteCategory.comp_apply]
  exact congrArg ((wholeModel R k ht (q+1)).inv) hd

theorem split_sections (h : U ⊔ V = ⊤) (q : ℕ)
    (c : (asComplex R (U ⊓ V) K).X q) (hf : IsFine R (K.X q)) :
    ∃ (a b : K.X q ⟶ K.X q)
      (x : (asComplex R U K).X q) (y : (asComplex R V K).X q),
      endSupport R (K.X q) a ⊆ U ∧ endSupport R (K.X q) b ⊆ V ∧
      (∀ p ∈ U, family R (K.X q) (U := U) x p =
        mapFamily R b (family R (K.X q) (U := U ⊓ V) c) p) ∧
      (∀ p ∈ V, family R (K.X q) (U := V) (-y) p =
        mapFamily R a (family R (K.X q) (U := U ⊓ V) c) p) ∧
      (resMap R K (inf_le_left : U ⊓ V ≤ U)).f q x - (resMap R K inf_le_right).f q y = c := by
  obtain ⟨a,b,u,v,ha,hb,hu,hv,he⟩ := MayerVietoris.fine_lift R (K.X q) h hf c
  refine ⟨a,b,u,-v,ha,hb,hu,?_,he⟩
  rw [neg_neg]
  exact hv

end ANNS.ChapterII.SheafModules.OpenDerived
