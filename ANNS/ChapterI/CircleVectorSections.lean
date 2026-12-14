module

public import ANNS.ChapterI.CircleSmoothOperators
public import ANNS.ChapterI.OneDimensionalPartials
public import ANNS.ChapterI.SmoothPartialLocality
public import ANNS.ChapterI.BundleChartCompactValues

/-! # Actual smooth sections of every trivial finite-rank circle bundle

The constructed angle charts and actual trivializations identify compatible
sections with tuples of smooth circle functions. Their canonical coordinate
partials are the genuine periodic iterated derivatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard

variable (T : ℝ) [Fact (0 < T)] (r : ℕ)

abbrev VectorBundle := Trivial (AddCircle T) (Fin r → ℂ)

def vectorBundleCover : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := r) (VectorBundle T r) where
  Index := (anglePartition T).Index
  countable := inferInstance
  chart i := smallChart T ((anglePartition T).chart i)
  chart_smooth i := smallChart_smooth T _
  trivialization _ := Trivial.trivialization (AddCircle T) (Fin r → ℂ)
  trivialization_mem _ := ⟨by exact Set.mem_singleton _⟩
  source_subset _ := by simp
  covers := (bundleCover T).covers
  compact i := SmoothFunctions.openCompactCover (smallChart T _).open_target
  compact_locally i := SmoothFunctions.openCompactCover_locally (smallChart T _).open_target

instance : Fintype (vectorBundleCover T r).Index := (anglePartition T).finite

theorem vectorBundleCover_one : vectorBundleCover T 1=bundleCover T := rfl

local instance : Fact (0 < 2*Real.pi) := ⟨CircleSobolev.circle_period_pos⟩

def vectorSmoothSection (f : Fin r → CircleSobolev.smoothCircle) :
    ContMDiffSection 𝓘(ℝ,Fin 1 → ℝ) (Fin r → ℂ) ∞ (VectorBundle (2*Real.pi) r) :=
  ⟨fun x i ↦ (f i).val x,by
    intro x
    apply (Bundle.contMDiffAt_section_iff x).mpr
    change ContMDiffAt 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin r → ℂ) ∞ (fun y i ↦ (f i).val y) x
    exact contMDiffAt_pi_module_iff.mpr (fun i ↦ (smoothFunctionEquiv (f i)).property x)⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := r) (VectorBundle (2*Real.pi) r))

def vectorSmoothFamily (f : Fin r → CircleSobolev.smoothCircle) : C.compatible :=
  C.sectionFamily (vectorSmoothSection r f)

theorem glue_vectorSmoothFamily (f : Fin r → CircleSobolev.smoothCircle) (x : AddCircle (2*Real.pi)) :
    C.glue (vectorSmoothFamily r C f) x=fun i ↦ (f i).val x := by
  exact congrArg (fun s : ContMDiffSection 𝓘(ℝ,Fin 1 → ℝ) (Fin r → ℂ) ∞ (VectorBundle (2*Real.pi) r) ↦ s x)
    (C.glue_sectionFamily (vectorSmoothSection r f))

theorem glue_vector_component_smooth (f : C.compatible) (i : Fin r) :
    ContMDiff 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,ℂ) ∞ (fun x ↦ C.glue f x i) := by
  intro x
  have h := (Bundle.contMDiffAt_section_iff x).mp (C.glue_contMDiff f x)
  change ContMDiffAt 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin r → ℂ) ∞ (fun y ↦ C.glue f y) x at h
  exact contMDiffAt_pi_module_iff.mp h i

def vectorFamilyFunction (f : C.compatible) (i : Fin r) : CircleSobolev.smoothCircle :=
  ⟨⟨fun x ↦ C.glue f x i,(glue_vector_component_smooth r C f i).continuous⟩,
    (contMDiff_iff_periodic_lift (2*Real.pi)).mp (glue_vector_component_smooth r C f i)⟩

def vectorSmoothFamilyEquiv : (Fin r → CircleSobolev.smoothCircle) ≃ₗ[ℂ] C.compatible where
  toFun := vectorSmoothFamily r C
  invFun := vectorFamilyFunction r C
  left_inv f := by
    funext i
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact congrFun (glue_vectorSmoothFamily r C f x) i
  right_inv f := by
    apply C.glue_injective
    funext x
    rw [glue_vectorSmoothFamily]
    rfl
  map_add' f g := by
    apply C.glue_injective
    funext x
    change C.glue (vectorSmoothFamily r C (f+g)) x=C.globalEvaluation x (vectorSmoothFamily r C f+vectorSmoothFamily r C g)
    rw [map_add]
    change C.glue (vectorSmoothFamily r C (f+g)) x=
      C.glue (vectorSmoothFamily r C f) x+C.glue (vectorSmoothFamily r C g) x
    simp only [glue_vectorSmoothFamily]
    rfl
  map_smul' c f := by
    apply C.glue_injective
    funext x
    change C.glue (vectorSmoothFamily r C (c • f)) x=C.globalEvaluation x (c • vectorSmoothFamily r C f)
    rw [map_smul]
    change C.glue (vectorSmoothFamily r C (c • f)) x=c • C.glue (vectorSmoothFamily r C f) x
    simp only [glue_vectorSmoothFamily]
    rfl

theorem vector_bundle_coordinate (f : Fin r → CircleSobolev.smoothCircle)
    (j : (vectorBundleCover (2*Real.pi) r).Index) (a : Fin r) {y : Fin 1 → ℝ}
    (hy : y ∈ ((vectorBundleCover (2*Real.pi) r).chart j).target) :
    (vectorBundleCover (2*Real.pi) r).coordinateValue
      (vectorSmoothFamily r (vectorBundleCover (2*Real.pi) r) f) j y a=
        (f a).val (coordinate y : AddCircle (2*Real.pi)) := by
  change ((vectorBundleCover (2*Real.pi) r).coordinates (vectorSmoothSection r f) j a).val y=_
  rw [SmoothBundle.CoordinateCover.coordinates_apply _ _ _ _ hy]
  simp only [vectorBundleCover,Trivial.linearMapAt_trivialization,LinearMap.id_apply]
  rw [smallChart_symm]
  rfl

theorem vector_bundle_partial (f : Fin r → CircleSobolev.smoothCircle)
    (j : (vectorBundleCover (2*Real.pi) r).Index) (a : Fin r) {m : ℕ}
    (α : SmoothPartials.MultiIndex 1 m) {y : Fin 1 → ℝ}
    (hy : y ∈ ((vectorBundleCover (2*Real.pi) r).chart j).target) :
    SmoothPartials.coordinatePartial (Pi.basisFun ℝ (Fin 1)) α
      (fun z ↦ (vectorBundleCover (2*Real.pi) r).coordinateValue
        (vectorSmoothFamily r (vectorBundleCover (2*Real.pi) r) f) j z a) y=
      iteratedDeriv m (fun t : ℝ ↦ (f a).val (t : AddCircle (2*Real.pi))) (coordinate y) := by
  let C := vectorBundleCover (2*Real.pi) r
  let g : (Fin 1 → ℝ) → ℂ := fun z ↦ (f a).val (coordinate z : AddCircle (2*Real.pi))
  have he := SmoothPartials.partial_congr_on (Pi.basisFun ℝ (Fin 1)) α (C.chart j).open_target
    (fun z hz ↦ vector_bundle_coordinate r f j a hz)
  rw [he hy]
  have hg : ContDiff ℝ ∞ g := (CircleSobolev.smoothCircle_contDiff (f a)).comp coordinate.contDiff
  have H := SmoothPartials.one_partial_eq_iteratedDeriv hg α (coordinate y)
  simpa only [ContinuousLinearEquiv.symm_apply_apply,g,Function.comp_def,
    ContinuousLinearEquiv.apply_symm_apply] using H

end ANNS.CircleStandard
