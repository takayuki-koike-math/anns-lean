module

public import ANNS.ChapterI.CircleScalarWeakGeometry

/-! # Variable-coefficient Fredholm decomposition in the actual smooth topology

For every circle coordinate cover, the scalar smooth differential operator
has closed image in the existing Fréchet section space. Its solvability
condition and orthogonal decomposition use the actual L² realization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.CircleSobolev

theorem smoothL2_injective : Injective smoothL2 := by
  intro f g h
  apply smoothFourierLM_injective 0
  exact zeroFourierEquiv.injective h

end ANNS.CircleSobolev

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))

theorem familyL2_injective : Injective (familyL2 C) := by
  intro s t h
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  obtain ⟨g,rfl⟩ := (smoothFamilyEquiv C).surjective t
  simp only [smoothFamilyEquiv_apply,familyL2_smoothFamily] at h
  exact congrArg (smoothFamilyEquiv C) (smoothL2_injective h)

def familyScalar (m : ℕ) (a : Fin (m+1) → smoothCircle) : C.compatible →ₗ[ℂ] C.compatible :=
  (smoothFamilyEquiv C).toLinearMap.comp ((smoothOperator m a).comp (smoothFamilyEquiv C).symm.toLinearMap)

theorem familyScalar_smoothFamily (m : ℕ) (a : Fin (m+1) → smoothCircle) (f : smoothCircle) :
    familyScalar C m a (smoothFamily C f)=smoothFamily C (smoothOperator m a f) := by
  change smoothFamilyEquiv C (smoothOperator m a ((smoothFamilyEquiv C).symm (smoothFamilyEquiv C f)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem familyScalar_range_iff_l2 (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) (s : C.compatible) :
    s ∈ (familyScalar C (m+1) a).range ↔ familyL2 C s ∈ (circleScalarOperator (m+1) a).toFun.range := by
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  change smoothFamily C f ∈ _ ↔ familyL2 C (smoothFamily C f) ∈ _
  rw [familyL2_smoothFamily]
  change smoothFamily C f ∈ _ ↔ smoothL2 f ∈ _
  rw [← smoothOperator_range_iff_circleScalarRange m a ha]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨g,rfl⟩ := (smoothFamilyEquiv C).surjective s
    refine ⟨g,?_⟩
    apply (smoothFamilyEquiv C).injective
    exact (familyScalar_smoothFamily C (m+1) a g).symm.trans hs
  · rintro ⟨g,hg⟩
    exact ⟨smoothFamily C g,(familyScalar_smoothFamily C (m+1) a g).trans (congrArg (smoothFamily C) hg)⟩

theorem familyScalar_range_closed (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    IsClosed ((familyScalar C (m+1) a).range : Set C.compatible) := by
  have he : ((familyScalar C (m+1) a).range : Set C.compatible)=
      (familyL2 C) ⁻¹' ((circleScalarOperator (m+1) a).toFun.range : Set CircleL2) := by
    ext s
    exact familyScalar_range_iff_l2 C m a ha s
  rw [he]
  exact (circleScalarOperator_range_closed m a ha).preimage (familyL2 C).continuous

theorem familyScalar_decomposition (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) (s : C.compatible) :
    ∃ k b : C.compatible,
      k ∈ (familyScalar C (m+1) (scalarFormalAdjointCoefficients (m+1) a)).ker ∧
      b ∈ (familyScalar C (m+1) a).range ∧ k+b=s ∧ inner ℂ (familyL2 C k) (familyL2 C b)=0 := by
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  obtain ⟨k,g,hk,hfg,hi,_⟩ := circleScalar_smooth_decomposition m a ha f
  refine ⟨smoothFamily C k,smoothFamily C (smoothOperator (m+1) a g),?_,?_,?_,?_⟩
  · change familyScalar C (m+1) _ (smoothFamily C k)=0
    rw [familyScalar_smoothFamily,← scalarFormalAdjointTest_formula,hk]
    exact (smoothFamilyEquiv C).map_zero
  · exact ⟨smoothFamily C g,familyScalar_smoothFamily C (m+1) a g⟩
  · exact ((smoothFamilyEquiv C).map_add _ _).symm.trans (congrArg (smoothFamilyEquiv C) hfg)
  · rw [familyL2_smoothFamily,familyL2_smoothFamily]
    exact hi

theorem familyScalar_selfAdjoint_decomposition (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)
    (hformal : ∀ f : smoothCircle,scalarFormalAdjointTest (m+1) a f=smoothOperator (m+1) a f)
    (s : C.compatible) :
    ∃ k b : C.compatible,k ∈ (familyScalar C (m+1) a).ker ∧
      b ∈ (familyScalar C (m+1) a).range ∧ k+b=s ∧ inner ℂ (familyL2 C k) (familyL2 C b)=0 := by
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  obtain ⟨k,g,hk,hfg,hi⟩ := circleScalar_smooth_selfAdjoint_decomposition m a ha hformal f
  refine ⟨smoothFamily C k,smoothFamily C (smoothOperator (m+1) a g),?_,?_,?_,?_⟩
  · change familyScalar C (m+1) a (smoothFamily C k)=0
    rw [familyScalar_smoothFamily,hk]
    exact (smoothFamilyEquiv C).map_zero
  · exact ⟨smoothFamily C g,familyScalar_smoothFamily C (m+1) a g⟩
  · exact ((smoothFamilyEquiv C).map_add _ _).symm.trans (congrArg (smoothFamilyEquiv C) hfg)
  · rw [familyL2_smoothFamily,familyL2_smoothFamily]
    exact hi

theorem scalarBundleOperator_map (m : ℕ) (a : Fin (m+1) → smoothCircle) :
    (scalarBundleOperator m a).map=familyScalar (bundleCover (2*Real.pi)) m a := by
  apply LinearMap.ext
  intro s
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv (bundleCover (2*Real.pi))).surjective s
  simp only [smoothFamilyEquiv_apply,scalarBundleOperator_family,familyScalar_smoothFamily]

theorem scalarBundleOperator_range_closed (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) :
    IsClosed ((scalarBundleOperator (m+1) a).map.range : Set (bundleCover (2*Real.pi)).compatible) := by
  rw [scalarBundleOperator_map]
  exact familyScalar_range_closed _ m a ha

end ANNS.CircleStandard
