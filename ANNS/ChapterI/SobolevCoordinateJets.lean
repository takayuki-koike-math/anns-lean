module

public import ANNS.ChapterI.SquareSmoothPartitions
public import ANNS.ChapterI.CompactSmoothL2Jets
public import ANNS.ChapterI.CompactZeroExtension
public import ANNS.ChapterI.SmoothBundleCover

/-! # The genuine localized coordinates used in the Sobolev norm

The coordinates of χᵢs are extended by zero in their chart. Smoothness and
compact support of this extension are conclusions. The square partition
ensures that these localized coordinates still separate actual sections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Set Function Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))

def sobolevCarrier (i : P.Index) : Set E := C.chart (P.chart i) '' tsupport (P.weight i)

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem sobolevCarrier_compact (i : P.Index) : IsCompact (C.sobolevCarrier P i) :=
  (P.compact i).image_of_continuousOn ((C.chart (P.chart i)).continuousOn.mono (P.subordinate i))

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem sobolevCarrier_subset (i : P.Index) :
    C.sobolevCarrier P i ⊆ (C.chart (P.chart i)).target :=
  by rintro y ⟨x,hx,rfl⟩; exact (C.chart (P.chart i)).map_source (P.subordinate i hx)

def sobolevRaw (f : C.compatible) (i : P.Index) (a : Fin r) (y : E) : ℂ :=
  (P.weight i ((C.chart (P.chart i)).symm y) : ℂ)*(f.val (P.chart i) a).val y

theorem sobolevRaw_smooth (f : C.compatible) (i : P.Index) (a : Fin r) :
    ContDiffOn ℝ ∞ (C.sobolevRaw P f i a) (C.chart (P.chart i)).target := by
  have hw : ContDiffOn ℝ ∞ (fun y ↦ P.weight i ((C.chart (P.chart i)).symm y))
      (C.chart (P.chart i)).target :=
    contMDiffOn_iff_contDiffOn.mp ((P.weight i).property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth (P.chart i))))
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hw).mul (f.val (P.chart i) a).property.1

theorem sobolevRaw_zero (f : C.compatible) (i : P.Index) (a : Fin r) :
    ∀ y ∈ (C.chart (P.chart i)).target,y ∉ C.sobolevCarrier P i → C.sobolevRaw P f i a y=0 := by
  intro y hy hn
  have hs : (C.chart (P.chart i)).symm y ∉ tsupport (P.weight i) := by
    intro h
    exact hn ⟨_,h,(C.chart (P.chart i)).right_inv hy⟩
  simp only [sobolevRaw,image_eq_zero_of_notMem_tsupport hs,Complex.ofReal_zero,zero_mul]

def sobolevCoordinate (f : C.compatible) (i : P.Index) (a : Fin r) : E → ℂ :=
  (C.chart (P.chart i)).target.indicator (C.sobolevRaw P f i a)

theorem sobolevCoordinate_smooth (f : C.compatible) (i : P.Index) (a : Fin r) :
    ContDiff ℝ ∞ (C.sobolevCoordinate P f i a) :=
  LocalCalculus.contDiff_indicator (C.chart (P.chart i)).open_target
    (C.sobolevCarrier_compact P i).isClosed (C.sobolevCarrier_subset P i)
    (C.sobolevRaw_smooth P f i a) (C.sobolevRaw_zero P f i a)

theorem sobolevCoordinate_compact (f : C.compatible) (i : P.Index) (a : Fin r) :
    HasCompactSupport (C.sobolevCoordinate P f i a) :=
  LocalCalculus.hasCompactSupport_indicator (C.sobolevCarrier_compact P i)
    (C.sobolevRaw_zero P f i a)

def sobolevCoordinateLM (i : P.Index) (a : Fin r) :
    C.compatible →ₗ[ℂ] SmoothFields.compactSubmodule E where
  toFun f := ⟨SmoothFields.ofContDiff E ℂ (C.sobolevCoordinate P f i a)
    (C.sobolevCoordinate_smooth P f i a),C.sobolevCoordinate_compact P f i a⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    change C.sobolevCoordinate P (f+g) i a y=
      C.sobolevCoordinate P f i a y+C.sobolevCoordinate P g i a y
    by_cases hy : y ∈ (C.chart (P.chart i)).target
    · simp only [sobolevCoordinate,indicator_of_mem hy,sobolevRaw]
      exact mul_add _ _ _
    · simp only [sobolevCoordinate,indicator_of_notMem hy,add_zero]
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    change C.sobolevCoordinate P (c • f) i a y=c • C.sobolevCoordinate P f i a y
    by_cases hy : y ∈ (C.chart (P.chart i)).target
    · simp only [sobolevCoordinate,indicator_of_mem hy,sobolevRaw]
      change _*(c*_)=c*(_*_)
      ring
    · simp only [sobolevCoordinate,indicator_of_notMem hy,smul_zero]

theorem sobolevCoordinate_at (f : C.compatible) (i : P.Index) (a : Fin r)
    {x : M} (hx : x ∈ (C.chart (P.chart i)).source) :
    C.sobolevCoordinate P f i a (C.chart (P.chart i) x)=
      (P.weight i x : ℂ)*(f.val (P.chart i) a).val (C.chart (P.chart i) x) := by
  rw [sobolevCoordinate,indicator_of_mem ((C.chart (P.chart i)).map_source hx)]
  simp only [sobolevRaw,(C.chart (P.chart i)).left_inv hx]

theorem sobolevCoordinate_injective :
    Injective (fun f : C.compatible ↦ fun (i : P.Index) (a : Fin r) ↦ C.sobolevCoordinateLM P i a f) := by
  intro f g h
  apply C.glue_injective
  funext x
  have hn : ∃ i : P.Index,P.weight i x ≠ 0 := by
    by_contra hn
    have hz : ∀ i : P.Index,P.weight i x=0 := by simpa using hn
    have H := P.sum_sq x
    simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at H
    exact zero_ne_one H
  obtain ⟨i,hi⟩ := hn
  have hx := P.subordinate i (subset_closure hi)
  rw [C.glue_eq f (P.chart i) hx,C.glue_eq g (P.chart i) hx]
  unfold localValue
  congr 1
  funext a
  have he := congrArg (fun z : SmoothFields.compactSubmodule E ↦ z.val.val (C.chart (P.chart i) x))
    (congrFun (congrFun h i) a)
  change C.sobolevCoordinate P f i a (C.chart (P.chart i) x)=
    C.sobolevCoordinate P g i a (C.chart (P.chart i) x) at he
  rw [C.sobolevCoordinate_at P f i a hx,C.sobolevCoordinate_at P g i a hx] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hi) he

end ANNS.SmoothBundle.CoordinateCover
