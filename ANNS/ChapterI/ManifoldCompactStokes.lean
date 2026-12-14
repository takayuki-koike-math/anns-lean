module

public import ANNS.ChapterI.AtlasExteriorIntegral

/-! # Stokes on an oriented manifold without boundary

Actual scalar tangent forms are split by a constructed finite smooth partition.
Each term is supported in one chart, where compact zero extension proves
Stokes. No Stokes, integrability, or partition identity is an external input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldExteriorDerivative
open BoxFormStokes OrientedAtlasIntegral

variable {n : ℕ} {M A : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

def coordinateLM (c : OpenPartialHomeomorph M (Model n)) (y : Model n) :
    Section (E := Model n) (M := M) n →ₗ[ℝ] Form n where
  toFun η := coordinate c η y
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

def weightedSection (w : M → ℝ) (η : Section (E := Model n) (M := M) n) :
    Section (E := Model n) (M := M) n := fun x ↦ w x • η x

theorem coordinate_weighted (c : OpenPartialHomeomorph M (Model n)) (w : M → ℝ)
    (η : Section (E := Model n) (M := M) n) (y : Model n) :
    coordinate c (weightedSection w η) y=w (c.symm y) • coordinate c η y := by
  ext v
  rfl

theorem weighted_coordinate_smooth (c : OpenPartialHomeomorph M (Model n))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Model n) ∞ M)
    (w : C^∞⟮𝓘(ℝ,Model n),M;𝓘(ℝ),ℝ⟯)
    (η : Section (E := Model n) (M := M) n)
    (hη : ContDiffOn ℝ ∞ (coordinate c η) c.target) :
    ContDiffOn ℝ ∞ (coordinate c (weightedSection w η)) c.target := by
  have hw : ContDiffOn ℝ ∞ (fun y ↦ w (c.symm y)) c.target :=
    contMDiffOn_iff_contDiffOn.mp
      (w.property.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc))
  exact (hw.smul hη).congr (fun y _ ↦ coordinate_weighted c w η y)

theorem derivativeCoefficients_sum (c : A → OpenPartialHomeomorph M (Model n))
    {J : Type*} (s : Finset J) (η : J → Section (E := Model n) (M := M) n)
    (hη : ∀ j ∈ s,∀ i,ContDiffOn ℝ ∞ (coordinate (c i) (η j)) (c i).target)
    (i : A) {y : Model n} (hy : y ∈ (c i).target) :
    derivativeCoefficients c (∑ j ∈ s,η j) i y=∑ j ∈ s,derivativeCoefficients c (η j) i y := by
  classical
  have he : coordinate (c i) (∑ j ∈ s,η j)=∑ j ∈ s,coordinate (c i) (η j) := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [coordinate,Finset.sum_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sum_apply]
  unfold derivativeCoefficients
  rw [he]
  change ExteriorPairing.evaluate (frame n) (ExteriorDerivative.alternation _ ℂ n
    (fderiv ℝ (∑ j ∈ s,coordinate (c i) (η j)) y))=_
  rw [fderiv_sum (fun j hj ↦ ((hη j hj i).differentiableOn (by simp)).differentiableAt
    ((c i).open_target.mem_nhds hy))]
  simp only [map_sum]
  rfl

variable (c : A → OpenPartialHomeomorph M (Model n))
    [IsManifold 𝓘(ℝ,Model n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (C : OrientedCover c)

theorem manifold_compact_stokes (K : Compacts M)
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hηK : ∀ x ∉ K,η x=0) :
    integral c volume C K (derivativeCoefficients c η)=0 := by
  classical
  let P := compactPartition c C K
  let ζ : P.Index → Section (E := Model n) (M := M) n :=
    fun j ↦ weightedSection (P.weight j) η
  have hs (j : P.Index) (i : A) : ContDiffOn ℝ ∞ (coordinate (c i) (ζ j)) (c i).target :=
    weighted_coordinate_smooth (c i) (C.smooth i) (P.weight j) η (hη i)
  have hζK (j : P.Index) : ∀ x ∉ K,ζ j x=0 := by
    intro x hx
    change P.weight j x • η x=0
    rw [hηK x hx]
    ext v
    simp
  have hζL (j : P.Index) : ∀ x ∉ tsupport (P.weight j),ζ j x=0 := by
    intro x hx
    change P.weight j x • η x=0
    rw [image_eq_zero_of_notMem_tsupport hx]
    ext v
    simp
  have he : (∑ j : P.Index,ζ j)=η := by
    funext x
    ext v
    simp only [Finset.sum_apply,ContinuousAlternatingMap.sum_apply]
    change (∑ j : P.Index,P.weight j x • η x v)=η x v
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ K
    · rw [P.sum_eq_one x hx,one_smul]
    · rw [hηK x hx]
      simp
  have hpieces (j : P.Index) : integral c volume C K (derivativeCoefficients c (ζ j))=0 := by
    let L : Compacts M := ⟨tsupport (P.weight j),P.compact j⟩
    rw [integral_support_independent c volume C K L _
      (derivativeCoefficients_locallyIntegrable c (ζ j) (hs j))
      (derivativeCoefficients_supported c (ζ j) K.isCompact.isClosed (hζK j))
      (derivativeCoefficients_supported c (ζ j) (isClosed_tsupport _) (hζL j))
      (derivativeCoefficients_compatible c C (ζ j) (hs j))]
    exact atlas_stokes_single_chart c C L (ζ j) (hs j) (hζL j) (P.chart j) (P.subordinate j)
  calc
    _=integral c volume C K (∑ j : P.Index,derivativeCoefficients c (ζ j)) := by
      apply OrientedAtlasIntegral.integral_congr_ae
      intro i
      filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with y hy
      rw [← he]
      simpa only [Finset.sum_apply] using derivativeCoefficients_sum c Finset.univ ζ (fun j _ ↦ hs j) i hy
    _=∑ j : P.Index,integral c volume C K (derivativeCoefficients c (ζ j)) :=
      integral_sum c volume C Finset.univ K _
        (fun j _ ↦ derivativeCoefficients_locallyIntegrable c (ζ j) (hs j))
    _=0 := Finset.sum_eq_zero (fun j _ ↦ hpieces j)

end ANNS.ManifoldExteriorDerivative
