module

public import ANNS.ChapterI.LocalLpSupportedSection
public import ANNS.ChapterI.LocalL2Separation

/-! # Reconstructing actual sections from finitely many local functions

Each function is returned through the actual inverse trivialization and
weighted by the square partition. For localized coordinates the sum is
exactly the original section, pointwise, before taking any a.e. quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))

def weightedLocalLift (i : P.Index) (f : Fin r → E → ℂ) (x : M) : B x :=
  (P.weight i x : ℂ) • (C.trivialization (P.chart i)).symmₗ ℂ x
    (fun a ↦ f a (C.chart (P.chart i) x))

theorem weightedLocalLift_zero (i : P.Index) (f : Fin r → E → ℂ) {x : M}
    (hx : x ∉ tsupport (P.weight i)) : C.weightedLocalLift P i f x=0 := by
  simp only [weightedLocalLift,image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,zero_smul]

theorem weightedLocalLift_coordinate (i : P.Index) (f : Fin r → E → ℂ) {y : E}
    (hy : y ∈ (C.chart (P.chart i)).target) (a : Fin r) :
    C.sectionCoordinate (C.weightedLocalLift P i f) (P.chart i) y a=
      (P.weight i ((C.chart (P.chart i)).symm y) : ℂ) * f a y := by
  simp only [sectionCoordinate,weightedLocalLift,map_smul,
    (C.trivialization (P.chart i)).linearMapAt_symmₗ
      (C.source_subset (P.chart i) ((C.chart (P.chart i)).map_target hy)),
    (C.chart (P.chart i)).right_inv hy,Pi.smul_apply,smul_eq_mul]

def reconstructLocalFunctions (f : P.Index → Fin r → E → ℂ) : ∀ x,B x :=
  ∑ i,C.weightedLocalLift P i (f i)

theorem weightedLocalLift_localized (s : ∀ x,B x) (i : P.Index) (x : M) :
    C.weightedLocalLift P i (C.localizedL2Function P s i) x=(P.weight i x : ℂ)^2 • s x := by
  by_cases hx : x ∈ (C.chart (P.chart i)).source
  · have hcoord : (fun a ↦ C.localizedL2Function P s i a (C.chart (P.chart i) x))=
        (P.weight i x : ℂ) • (C.trivialization (P.chart i)).linearMapAt ℂ x (s x) := by
      funext a
      simp only [localizedL2Function,indicator_of_mem ((C.chart (P.chart i)).map_source hx),
        localizedL2Raw,sectionCoordinate,Pi.smul_apply,smul_eq_mul]
      exact congrArg (fun z : M ↦ (P.weight i z : ℂ) *
        (C.trivialization (P.chart i)).linearMapAt ℂ z (s z) a) ((C.chart (P.chart i)).left_inv hx)
    rw [weightedLocalLift,hcoord,map_smul,
      (C.trivialization (P.chart i)).symmₗ_linearMapAt (C.source_subset (P.chart i) hx),
      smul_smul,pow_two]
  · have hn : x ∉ tsupport (P.weight i) := fun h ↦ hx (P.subordinate i h)
    simp only [C.weightedLocalLift_zero P i _ hn,image_eq_zero_of_notMem_tsupport hn,
      Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_smul]

theorem reconstruct_localized (s : ∀ x,B x) :
    C.reconstructLocalFunctions P (C.localizedL2Function P s)=s := by
  funext x
  change (∑ i,C.weightedLocalLift P i (C.localizedL2Function P s i)) x=s x
  rw [Finset.sum_apply]
  simp_rw [C.weightedLocalLift_localized P s]
  rw [← Finset.sum_smul]
  have hsum : ∑ i,(P.weight i x : ℂ)^2=1 := by exact_mod_cast P.sum_sq x
  rw [hsum,one_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem weightedLocalLift_locallyL2 (i : P.Index) (f : Fin r → E → ℂ)
    (hf : ∀ a,MemLp (f a) 2 μ) : C.LocallyLpSection μ 2 (C.weightedLocalLift P i f) := by
  apply C.locallyLpSection_of_supported_chart μ 2 _ (P.chart i)
    (isClosed_tsupport _) (P.subordinate i) (fun x hx ↦ C.weightedLocalLift_zero P i f hx)
  intro a
  have hl : LocalLp.On (f a) 2 μ (C.chart (P.chart i)).target :=
    fun _ _ ↦ ⟨univ,Filter.univ_mem,by simpa using hf a⟩
  have hw : ContinuousOn (fun y ↦ (P.weight i ((C.chart (P.chart i)).symm y) : ℂ))
      (C.chart (P.chart i)).target :=
    Complex.continuous_ofReal.comp_continuousOn
      ((P.weight i).property.continuous.comp_continuousOn (C.chart (P.chart i)).continuousOn_symm)
  apply (hl.mul_continuousOn (C.chart (P.chart i)).open_target hw).congr
  filter_upwards [ae_restrict_mem (C.chart (P.chart i)).open_target.measurableSet] with y hy
  exact (C.weightedLocalLift_coordinate P i f hy a).symm

theorem reconstructLocalFunctions_locallyL2 (f : P.Index → Fin r → E → ℂ)
    (hf : ∀ i a,MemLp (f i a) 2 μ) : C.LocallyLpSection μ 2 (C.reconstructLocalFunctions P f) := by
  intro j a
  have h := LocalLp.on_finset_sum Finset.univ
    (fun i y ↦ C.sectionCoordinate (C.weightedLocalLift P i (f i)) j y a)
    (fun i _ ↦ C.weightedLocalLift_locallyL2 P μ i (f i) (hf i) j a)
  have he : (fun y ↦ C.sectionCoordinate (C.reconstructLocalFunctions P f) j y a)=
      ∑ i,fun y ↦ C.sectionCoordinate (C.weightedLocalLift P i (f i)) j y a := by
    funext y
    simp only [reconstructLocalFunctions,sectionCoordinate,Finset.sum_apply,map_sum]
  rw [he]
  exact h

end ANNS.SmoothBundle.CoordinateCover
