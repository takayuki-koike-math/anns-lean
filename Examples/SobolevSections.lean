module

import ANNS.ChapterI.SobolevNormFormula

/-! Use the actual Sobolev Hilbert completion for a fixed atlas and square partition. -/

noncomputable section
open Set Function Bundle MeasureTheory
open scoped ContDiff Manifold
open ANNS

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source)) (k : ℕ)

example : CompleteSpace (C.SobolevSpace P k) := inferInstance

example : InnerProductSpace ℂ (C.SobolevSpace P k) := inferInstance

example : Injective (C.sobolevInclusion P k) := C.sobolevInclusion_injective P k

example : DenseRange (C.sobolevInclusion P k) := C.sobolevInclusion_dense P k

-- The zero vector in the completion represents only the zero smooth section.
example (s : C.compatible) (hs : C.sobolevInclusion P k s=0) : s=0 :=
  C.sobolevInclusion_injective P k (hs.trans (map_zero (C.sobolevInclusion P k)).symm)

-- Every derivative is the actual canonical multiindex partial of χᵢs.
example (s : C.compatible) :
    ‖C.sobolevInclusion P k s‖^2=
      ∑ z : C.SobolevJetIndex P k,∫ x in (C.chart (P.chart z.1)).target,
        ‖SmoothPartials.coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2.2.2
          (C.sobolevRaw P s z.1 z.2.1) x‖^2 :=
  C.sobolev_norm_sq_coordinates P k s
