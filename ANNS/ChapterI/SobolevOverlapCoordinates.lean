module

public import ANNS.ChapterI.SobolevCoordinateJets
public import ANNS.ChapterI.SmoothBundleTopology
public import ANNS.ChapterI.SmoothBundleTransitionBounds

/-! # The actual overlap decomposition for two Sobolev norm choices

Multiplying a target localization by the squares of the source partition
decomposes it into compactly supported pieces on genuine chart overlaps.
Every piece is a smooth zero extension. The matrix pullback formula uses
the actual bundle transition and preserves the underlying global section.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFields

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C D : CoordinateCover (E := E) (r := r) B)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))
    (Q : SquareSmoothPartition (E := E) (fun j ↦ (D.chart j).source))

def overlapCarrier (i : Q.Index) (j : P.Index) : Set E :=
  D.chart (Q.chart i) '' (tsupport (Q.weight i) ∩ tsupport (P.weight j))

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
  [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem overlapCarrier_compact (i : Q.Index) (j : P.Index) :
    IsCompact (C.overlapCarrier D P Q i j) :=
  ((Q.compact i).inter_right (isClosed_tsupport (P.weight j))).image_of_continuousOn
    ((D.chart (Q.chart i)).continuousOn.mono (fun _ hx ↦ Q.subordinate i hx.1))

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
  [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem overlapCarrier_subset (i : Q.Index) (j : P.Index) :
    C.overlapCarrier D P Q i j ⊆ (D.mixedTransition C (Q.chart i) (P.chart j)).source := by
  rintro y ⟨x,hx,rfl⟩
  refine ⟨(D.chart (Q.chart i)).map_source (Q.subordinate i hx.1),?_⟩
  change (D.chart (Q.chart i)).symm (D.chart (Q.chart i) x) ∈ (C.chart (P.chart j)).source
  rw [(D.chart (Q.chart i)).left_inv (Q.subordinate i hx.1)]
  exact P.subordinate j hx.2

def overlapRaw (f : C.compatible) (i : Q.Index) (j : P.Index) (a : Fin r) (y : E) : ℂ :=
  (P.weight j ((D.chart (Q.chart i)).symm y) : ℂ)^2 *
    D.sobolevRaw Q (C.changeCover D f) i a y

theorem overlapRaw_smooth (f : C.compatible) (i : Q.Index) (j : P.Index) (a : Fin r) :
    ContDiffOn ℝ ∞ (C.overlapRaw D P Q f i j a) (D.chart (Q.chart i)).target := by
  have hw : ContDiffOn ℝ ∞ (fun y ↦ P.weight j ((D.chart (Q.chart i)).symm y))
      (D.chart (Q.chart i)).target :=
    contMDiffOn_iff_contDiffOn.mp ((P.weight j).property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (D.chart_smooth (Q.chart i))))
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hw).pow 2).mul
    (D.sobolevRaw_smooth Q (C.changeCover D f) i a)

theorem overlapRaw_zero (f : C.compatible) (i : Q.Index) (j : P.Index) (a : Fin r) :
    ∀ y ∈ (D.chart (Q.chart i)).target,y ∉ C.overlapCarrier D P Q i j →
      C.overlapRaw D P Q f i j a y=0 := by
  intro y hy hn
  by_cases hp : (D.chart (Q.chart i)).symm y ∈ tsupport (P.weight j)
  · have hq : (D.chart (Q.chart i)).symm y ∉ tsupport (Q.weight i) :=
      fun h ↦ hn ⟨_,⟨h,hp⟩,(D.chart (Q.chart i)).right_inv hy⟩
    simp only [overlapRaw,sobolevRaw,image_eq_zero_of_notMem_tsupport hq,
      Complex.ofReal_zero,zero_mul,mul_zero]
  · simp only [overlapRaw,image_eq_zero_of_notMem_tsupport hp,Complex.ofReal_zero,
      zero_pow (by decide : 2 ≠ 0),zero_mul]

def overlapCoordinate (f : C.compatible) (i : Q.Index) (j : P.Index) (a : Fin r) : E → ℂ :=
  (D.chart (Q.chart i)).target.indicator (C.overlapRaw D P Q f i j a)

theorem overlapCoordinate_smooth (f : C.compatible) (i : Q.Index) (j : P.Index) (a : Fin r) :
    ContDiff ℝ ∞ (C.overlapCoordinate D P Q f i j a) :=
  LocalCalculus.contDiff_indicator (D.chart (Q.chart i)).open_target
    (C.overlapCarrier_compact D P Q i j).isClosed
    (fun _ hx ↦ (C.overlapCarrier_subset D P Q i j hx).1)
    (C.overlapRaw_smooth D P Q f i j a) (C.overlapRaw_zero D P Q f i j a)

theorem overlapCoordinate_tsupport (f : C.compatible) (i : Q.Index) (j : P.Index) (a : Fin r) :
    tsupport (C.overlapCoordinate D P Q f i j a) ⊆ C.overlapCarrier D P Q i j :=
  LocalCalculus.indicator_tsupport_subset (C.overlapCarrier_compact D P Q i j).isClosed
    (C.overlapRaw_zero D P Q f i j a)

def overlapCompact (f : C.compatible) (i : Q.Index) (j : P.Index) (a : Fin r) : compactSubmodule E :=
  ⟨SmoothFields.ofContDiff E ℂ _ (C.overlapCoordinate_smooth D P Q f i j a),
    (C.overlapCarrier_compact D P Q i j).of_isClosed_subset (isClosed_tsupport _)
      (C.overlapCoordinate_tsupport D P Q f i j a)⟩

theorem overlapCoordinate_sum (f : C.compatible) (i : Q.Index) (a : Fin r) :
    (∑ j : P.Index,C.overlapCoordinate D P Q f i j a)=
      D.sobolevCoordinate Q (C.changeCover D f) i a := by
  funext y
  by_cases hy : y ∈ (D.chart (Q.chart i)).target
  · simp only [Finset.sum_apply,overlapCoordinate,indicator_of_mem hy,overlapRaw,
      sobolevCoordinate,← Finset.sum_mul]
    have hs : ∑ j : P.Index,(P.weight j ((D.chart (Q.chart i)).symm y) : ℂ)^2=1 := by
      exact_mod_cast P.sum_sq ((D.chart (Q.chart i)).symm y)
    rw [hs,one_mul]
  · simp only [Finset.sum_apply,overlapCoordinate,indicator_of_notMem hy,
      Finset.sum_const_zero,sobolevCoordinate]

theorem overlapCompact_sum (f : C.compatible) (i : Q.Index) (a : Fin r) :
    (∑ j : P.Index,C.overlapCompact D P Q f i j a)=
      D.sobolevCoordinateLM Q i a (C.changeCover D f) := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  change (valueLM E ℂ ((compactSubmodule E).subtype
    (∑ j : P.Index,C.overlapCompact D P Q f i j a))) y=_
  simp only [map_sum,ContinuousMap.sum_apply]
  change (∑ j : P.Index,C.overlapCoordinate D P Q f i j a y)=
    D.sobolevCoordinate Q (C.changeCover D f) i a y
  simpa only [Finset.sum_apply] using congrFun (C.overlapCoordinate_sum D P Q f i a) y

def overlapMatrix (i : Q.Index) (j : P.Index) (a b : Fin r) (y : E) : ℂ :=
  (Q.weight i ((D.chart (Q.chart i)).symm y) : ℂ) *
    (P.weight j ((D.chart (Q.chart i)).symm y) : ℂ) *
      D.mixedMatrix C (Q.chart i) (P.chart j) y a b

theorem overlapMatrix_smooth (i : Q.Index) (j : P.Index) (a b : Fin r) :
    ContDiffOn ℝ ∞ (C.overlapMatrix D P Q i j a b)
      (D.mixedTransition C (Q.chart i) (P.chart j)).source := by
  have hcomp (w : C^∞⟮𝓘(ℝ,E),M;𝓘(ℝ),ℝ⟯) :
      ContDiffOn ℝ ∞ (fun y ↦ (w ((D.chart (Q.chart i)).symm y) : ℂ))
        (D.mixedTransition C (Q.chart i) (P.chart j)).source :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp
      (w.property.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas (D.chart_smooth (Q.chart i))).mono inter_subset_left)))
  exact ((hcomp (Q.weight i)).mul (hcomp (P.weight j))).mul
    (D.mixedMatrix_smooth C (Q.chart i) (P.chart j) a b)

theorem overlapCoordinate_matrix (f : C.compatible) (i : Q.Index) (j : P.Index) (a : Fin r) :
    EqOn (C.overlapCoordinate D P Q f i j a)
      (fun y ↦ ∑ b : Fin r,C.overlapMatrix D P Q i j a b y *
        C.sobolevCoordinate P f j b (D.mixedTransition C (Q.chart i) (P.chart j) y))
      (D.mixedTransition C (Q.chart i) (P.chart j)).source := by
  intro y hy
  let e := D.mixedTransition C (Q.chart i) (P.chart j)
  have hD : D.sectionCoordinate (C.glue f) (Q.chart i) y a=
      ((C.changeCover D f).val (Q.chart i) a).val y := by
    rw [← C.changeCover_preserves_section D f]
    exact congrFun (D.coordinate_glue (C.changeCover D f) (Q.chart i) hy.1) a
  have hC (b : Fin r) : C.sectionCoordinate (C.glue f) (P.chart j) (e y) b=
      (f.val (P.chart j) b).val (e y) :=
    congrFun (C.coordinate_glue f (P.chart j) (e.mapsTo hy).1) b
  have hcoord : ((C.changeCover D f).val (Q.chart i) a).val y=
      ∑ b : Fin r,D.mixedMatrix C (Q.chart i) (P.chart j) y a b * (f.val (P.chart j) b).val (e y) := by
    rw [← hD,D.sectionCoordinate_mixed C (C.glue f) (Q.chart i) (P.chart j) hy a]
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun z ↦ D.mixedMatrix C (Q.chart i) (P.chart j) y a b * z) (hC b)
  have hyD : y ∈ (D.chart (Q.chart i)).target := hy.1
  have hyC : e y ∈ (C.chart (P.chart j)).target := (e.mapsTo hy).1
  have hi : (C.chart (P.chart j)).symm (e y)=(D.chart (Q.chart i)).symm y :=
    D.mixedTransition_inverse C (Q.chart i) (P.chart j) hy
  have hs (b : Fin r) : C.sobolevCoordinate P f j b (e y)=
      (P.weight j ((D.chart (Q.chart i)).symm y) : ℂ) * (f.val (P.chart j) b).val (e y) := by
    rw [sobolevCoordinate,indicator_of_mem hyC,sobolevRaw,hi]
  change C.overlapCoordinate D P Q f i j a y=
    ∑ b : Fin r,C.overlapMatrix D P Q i j a b y * C.sobolevCoordinate P f j b (e y)
  rw [overlapCoordinate,indicator_of_mem hyD,overlapRaw,sobolevRaw]
  rw [hcoord]
  simp only [hs,overlapMatrix]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

end ANNS.SmoothBundle.CoordinateCover
