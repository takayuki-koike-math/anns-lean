module

public import ANNS.ChapterI.CircleBundleCharts
public import ANNS.ChapterI.SobolevCoordinateJets

/-! # Smooth circle functions are the actual compatible bundle sections

This is an identification of the underlying functions, before completion.
The localized coordinates are the zero extensions of the actual products
of the constructed partition weights and periodic functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard
local instance : Fact (0 < 2*Real.pi) := ⟨CircleSobolev.circle_period_pos⟩

def smoothSection (f : CircleSobolev.smoothCircle) :
    ContMDiffSection 𝓘(ℝ,Fin 1 → ℝ) (Fin 1 → ℂ) ∞ (LineBundle (2*Real.pi)) :=
  ⟨fun x _ ↦ f.val x,by
    intro x
    apply (Bundle.contMDiffAt_section_iff x).mpr
    change ContMDiffAt 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin 1 → ℂ) ∞ (fun y _ ↦ f.val y) x
    exact contMDiffAt_pi_module_iff.mpr (fun _ ↦ (smoothFunctionEquiv f).property x)⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))

def smoothFamily (f : CircleSobolev.smoothCircle) : C.compatible := C.sectionFamily (smoothSection f)

theorem glue_smoothFamily (f : CircleSobolev.smoothCircle) (x : AddCircle (2*Real.pi)) :
    C.glue (smoothFamily C f) x=fun _ ↦ f.val x := by
  exact congrArg (fun s : ContMDiffSection 𝓘(ℝ,Fin 1 → ℝ) (Fin 1 → ℂ) ∞ (LineBundle (2*Real.pi)) ↦ s x)
    (C.glue_sectionFamily (smoothSection f))

theorem glue_scalar_smooth (f : C.compatible) :
    ContMDiff 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,ℂ) ∞ (fun x ↦ C.glue f x 0) := by
  intro x
  have h := (Bundle.contMDiffAt_section_iff x).mp (C.glue_contMDiff f x)
  change ContMDiffAt 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin 1 → ℂ) ∞ (fun y ↦ C.glue f y) x at h
  exact contMDiffAt_pi_module_iff.mp h 0

def familyFunction (f : C.compatible) : CircleSobolev.smoothCircle :=
  ⟨⟨fun x ↦ C.glue f x 0,(glue_scalar_smooth C f).continuous⟩,
    (contMDiff_iff_periodic_lift (2*Real.pi)).mp (glue_scalar_smooth C f)⟩

theorem familyFunction_smoothFamily (f : CircleSobolev.smoothCircle) :
    familyFunction C (smoothFamily C f)=f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact congrFun (glue_smoothFamily C f x) 0

theorem smoothFamily_familyFunction (f : C.compatible) :
    smoothFamily C (familyFunction C f)=f := by
  apply C.glue_injective
  funext x i
  rw [glue_smoothFamily]
  exact congrArg (C.glue f x) (Subsingleton.elim 0 i)

def smoothFamilyEquiv : CircleSobolev.smoothCircle ≃ₗ[ℂ] C.compatible where
  toFun := smoothFamily C
  invFun := familyFunction C
  left_inv := familyFunction_smoothFamily C
  right_inv := smoothFamily_familyFunction C
  map_add' f g := by
    apply C.glue_injective
    funext x
    change C.glue (smoothFamily C (f+g)) x=C.globalEvaluation x (smoothFamily C f+smoothFamily C g)
    rw [map_add]
    change C.glue (smoothFamily C (f+g)) x=C.glue (smoothFamily C f) x+C.glue (smoothFamily C g) x
    simp only [glue_smoothFamily]
    rfl
  map_smul' c f := by
    apply C.glue_injective
    funext x
    change C.glue (smoothFamily C (c • f)) x=C.globalEvaluation x (c • smoothFamily C f)
    rw [map_smul]
    change C.glue (smoothFamily C (c • f)) x=c • C.glue (smoothFamily C f) x
    simp only [glue_smoothFamily]
    rfl

@[simp] theorem smoothFamilyEquiv_apply (f : CircleSobolev.smoothCircle) :
    smoothFamilyEquiv C f=smoothFamily C f := rfl

variable {C}

theorem bundle_smoothFamily_coordinate (f : CircleSobolev.smoothCircle)
    (i : (bundleCover (2*Real.pi)).Index) (a : Fin 1) {y : Fin 1 → ℝ}
    (hy : y ∈ ((bundleCover (2*Real.pi)).chart i).target) :
    ((smoothFamily (bundleCover (2*Real.pi)) f).val i a).val y=
      f.val (coordinate y : AddCircle (2*Real.pi)) := by
  rw [show ((smoothFamily (bundleCover (2*Real.pi)) f).val i a).val y=
    ((bundleCover (2*Real.pi)).coordinates (smoothSection f) i a).val y from rfl,
    SmoothBundle.CoordinateCover.coordinates_apply _ _ _ _ hy]
  simp only [bundleCover,Bundle.Trivial.linearMapAt_trivialization,LinearMap.id_apply]
  rw [smallChart_symm]
  rfl

theorem bundle_sobolevCoordinate (f : CircleSobolev.smoothCircle)
    (i : (bundlePartition (2*Real.pi)).Index) (a : Fin 1) (y : Fin 1 → ℝ) :
    (bundleCover (2*Real.pi)).sobolevCoordinate (bundlePartition (2*Real.pi))
        (smoothFamily (bundleCover (2*Real.pi)) f) i a y=
      ((bundleCover (2*Real.pi)).chart i).target.indicator
        (fun z ↦ ((anglePartition (2*Real.pi)).weight i (coordinate z : AddCircle (2*Real.pi)) : ℂ)*
          f.val (coordinate z : AddCircle (2*Real.pi))) y := by
  by_cases hy : y ∈ ((bundleCover (2*Real.pi)).chart i).target
  · simp only [SmoothBundle.CoordinateCover.sobolevCoordinate,
      show (bundlePartition (2*Real.pi)).chart i=i from rfl,indicator_of_mem hy,
      SmoothBundle.CoordinateCover.sobolevRaw]
    change ((anglePartition (2*Real.pi)).weight i
      ((smallChart (2*Real.pi) ((anglePartition (2*Real.pi)).chart i)).symm y) : ℂ)*
        ((smoothFamily (bundleCover (2*Real.pi)) f).val i a).val y=_
    rw [bundle_smoothFamily_coordinate f i a hy,smallChart_symm]
    rfl
  · simp only [SmoothBundle.CoordinateCover.sobolevCoordinate,
      show (bundlePartition (2*Real.pi)).chart i=i from rfl,indicator_of_notMem hy]

end ANNS.CircleStandard
