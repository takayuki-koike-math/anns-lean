module

public import ANNS.ChapterII.CechLowDegree
public import ANNS.ChapterII.ResolutionCycles
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # ANNS II.3.75. The zeroth cohomology is exactly the global sections -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable (F : X.Sheaf AddCommGrpCat.{u}) (U : ι → Opens X)

def augmentation : ModuleCat.of ℤ (S F.obj ⊤) ⟶ (complex F.obj U).X 0 :=
  ModuleCat.ofHom {
    toFun := fun s t ↦ res F.obj le_top s
    map_add' := by intro s t; funext i; exact map_add _ _ _
    map_smul' := by intro a s; funext i; exact map_zsmul _ _ _ }

theorem point_res {W : Opens X} (c : C F.obj U 0) (i : ι) (h : W ≤ U i) :
    res F.obj h (point F.obj U c i le_rfl) = point F.obj U c i h := by
  unfold point part
  rw [res_res]

theorem restrict_point (s : S F.obj ⊤) (i : ι) :
    point F.obj U (augmentation F U s) i le_rfl =
      res F.obj (le_top : U i ≤ ⊤) s := by
  exact res_res F.obj (show U i ≤ meet U (fun _ : Fin 1 ↦ i) from fun _ h _ ↦ h) le_top s

theorem compatible_iff (c : C F.obj U 0) :
    coboundary F.obj U 0 c = 0 ↔
      TopCat.Presheaf.IsCompatible F.obj U (fun i ↦ point F.obj U c i le_rfl) := by
  constructor
  · intro hc i j
    change res F.obj inf_le_left _ = res F.obj inf_le_right _
    rw [point_res,point_res]
    have h := delta_zero F.obj U c i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right
    rw [hc] at h
    exact (sub_eq_zero.mp (h.symm.trans (map_zero _))).symm
  · intro hc
    funext t
    have e : t = ![t 0,t 1] := by funext i; fin_cases i <;> rfl
    suffices ∀ i j, coboundary F.obj U 0 c ![i,j] = 0 by
      change coboundary F.obj U 0 c t = 0
      rw [e]
      exact this _ _
    intro i j
    let W := meet U ![i,j]
    have hi : W ≤ U i := fun _ h ↦ h 0
    have hj : W ≤ U j := fun _ h ↦ h 1
    have h := hc i j
    change res F.obj inf_le_left _ = res F.obj inf_le_right _ at h
    have d := congrArg (res F.obj (le_inf hi hj)) h
    rw [res_res,res_res,point_res,point_res] at d
    have hδ := delta_zero F.obj U c i j hi hj
    exact (res_id F.obj _).symm.trans (hδ.trans (sub_eq_zero.mpr d.symm))

theorem augmentation_closed (s : S F.obj ⊤) :
    coboundary F.obj U 0 (augmentation F U s) = 0 := by
  apply (compatible_iff F U _).mpr
  intro i j
  change res F.obj (inf_le_left : U i ⊓ U j ≤ U i) (point F.obj U (augmentation F U s) i le_rfl) =
    res F.obj (inf_le_right : U i ⊓ U j ≤ U j) (point F.obj U (augmentation F U s) j le_rfl)
  rw [restrict_point,restrict_point,res_res,res_res]

variable (h : iSup U = ⊤)
include h

theorem gluing (c : C F.obj U 0) (hc : coboundary F.obj U 0 c = 0) :
    ∃! s : S F.obj ⊤, (augmentation F U) s = c := by
  obtain ⟨s,hs,huniq⟩ := F.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) h.ge _
    ((compatible_iff F U c).mp hc)
  refine ⟨s,?_,?_⟩
  · change (fun t : Fin 1 → ι ↦ res F.obj (le_top : meet U t ≤ ⊤) s) = c
    funext t
    have ht : meet U t ≤ U (t 0) := fun _ hx ↦ hx 0
    have he : res F.obj (le_top : U (t 0) ≤ ⊤) s = point F.obj U c (t 0) le_rfl := hs _
    have hd := congrArg (res F.obj ht) he
    rw [res_res,point_res] at hd
    exact hd.trans ((part_congr F.obj U c (hr := le_refl (meet U t))
      (by funext i; fin_cases i; rfl)).trans (res_id _ _))
  · intro t ht
    apply huniq
    intro i
    exact (restrict_point F U t i).symm.trans (congrArg (fun a : C F.obj U 0 ↦
      point F.obj U a i le_rfl) ht)

def example_3_75 : ModuleCat.of ℤ (S F.obj ⊤) ≅ H F.obj U 0 := by
  have hm : Mono (augmentation F U) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro s t he
    have hz := augmentation_closed F U t
    exact (gluing F U h _ hz).unique he rfl
  have e : augmentation F U ≫ (complex F.obj U).d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    have hz := augmentation_closed F U s
    rw [coboundary_eq] at hz
    exact hz
  refine ResolutionCycles.augmentationIso _ _ hm ⟨e,(ShortComplex.moduleCat_exact_iff _).mpr ?_⟩ ≪≫
    asIso ((complex F.obj U).homologyπ 0)
  intro c hc
  exact (gluing F U h c (by rw [coboundary_eq]; exact hc)).exists

end OrderedCech

end ANNS.ChapterII
