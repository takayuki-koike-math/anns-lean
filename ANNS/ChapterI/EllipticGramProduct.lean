module

public import ANNS.ChapterI.EllipticFrameFormula
public import ANNS.ChapterI.EllipticGramSmooth

/-! # Chartwise inner products before localization

The block attached to each partition index contains the metric and the volume density. We put the cutoff into both arguments.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

variable {K U : Set (Chart n)} {G : P.Index → Chart n → Block r}

def localVector (f : C.compatible) (i : P.Index) (y : Chart n) : Fiber r :=
  fun a ↦ C.sobolevCoordinate P f i a y

def localEnergy (D : Chart n → Block r) (i : P.Index)
    (s f : C.compatible) (y : Chart n) : ℂ :=
  gramPair (D y) (C.localVector P s i y) (C.localVector P f i y)

structure GramFormula (G : P.Index → Chart n → Block r) : Prop where
  smooth : ∀ i a b,ContDiffOn ℝ ∞ (fun y ↦ G i y a b) (C.chart (P.chart i)).target
  positive : ∀ i y,y ∈ (C.chart (P.chart i)).target → PositiveBlock (G i y)
  formula : ∀ s f : C.compatible,
    inner ℂ (e (C.sobolevInclusion P 0 s)) (e (C.sobolevInclusion P 0 f)) =
      ∑ i : P.Index,∫ y,C.localEnergy P (G i) i s f y

theorem localVector_eq (f : C.compatible) (i : P.Index) {y : Chart n}
    (hy : y ∈ (C.chart (P.chart i)).target) :
    C.localVector P f i y = C.weightFunction P i y • C.coordinateValue f (P.chart i) y := by
  funext a
  exact indicator_of_mem hy _

theorem localEnergy_zero {i : P.Index} {D : Chart n → Block r} {y : Chart n}
    {s f : C.compatible}
    (h : y ∈ (C.chart (P.chart i)).target →
      P.weight i ((C.chart (P.chart i)).symm y) = 0 ∨ C.glue f ((C.chart (P.chart i)).symm y) = 0) :
    C.localEnergy P D i s f y = 0 := by
  have hf : C.localVector P f i y = 0 := by
    by_cases hy : y ∈ (C.chart (P.chart i)).target
    · rw [C.localVector_eq P f i hy]
      rcases h hy with hw|hz
      · rw [weightFunction,hw,Complex.ofReal_zero,zero_smul]
      have ht := C.coordinate_glue f (P.chart i) hy
      rw [hz,map_zero] at ht
      rw [show C.coordinateValue f (P.chart i) y = 0 from ht.symm,smul_zero]
    funext a
    exact indicator_of_notMem hy _
  rw [localEnergy,hf,gramPair_zero]

end ANNS.SmoothBundle.CoordinateCover
