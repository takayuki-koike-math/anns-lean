module

public import ANNS.ChapterI.SobolevLocalL2Equivalence

/-! # Actual L² section coordinates and the weak jets of Sobolev sections

The order-zero coordinates of the Hilbert completion are precisely the
localized coordinates of its actual a.e. section class. The higher jets
are their distributional derivatives, so the identification preserves the
analytic meaning of every completed coordinate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold SchwartzMap

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

def localL2Coordinate (i : P.Index) (a : Fin r) :
    C.LocalL2Space volume P →L[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  (PiLp.proj 2 _ (i,a)).comp (C.localL2Embedding volume P).toContinuousLinearMap

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem localL2Coordinate_smooth (f : C.compatible) (i : P.Index) (a : Fin r) :
    C.localL2Coordinate P i a (C.smoothLocalL2Inclusion P volume f)=
      partialL2 (Pi.basisFun ℝ (Fin n)) volume (zeroIndex n) (C.sobolevCoordinateLM P i a f) :=
  C.localL2Jet_smooth volume P f i a (Pi.basisFun ℝ (Fin n))

theorem localL2Coordinate_sobolev (k : ℕ) (f : C.SobolevSpace P k) (i : P.Index) (a : Fin r) :
    C.localL2Coordinate P i a (C.sobolevToLocalL2 P k f)=
      C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k i a) f := by
  refine (C.sobolevInclusion_dense P k).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  rw [C.sobolevToLocalL2_inclusion P k,C.localL2Coordinate_smooth P,
    C.sobolevJetCoordinate_inclusion P k]
  rfl

theorem sobolevJetCoordinate_localL2_weak (k : ℕ) (z : C.SobolevJetIndex P k)
    (f : C.SobolevSpace P k) :
    Lp.toTemperedDistributionCLM ℂ volume 2 (C.sobolevJetCoordinate P k z f)=
      WeakJets.distributionWord ((canonicalWord z.2.2.2).map (Pi.basisFun ℝ (Fin n)))
        (Lp.toTemperedDistributionCLM ℂ volume 2
          (C.localL2Coordinate P z.1 z.2.1 (C.sobolevToLocalL2 P k f))) := by
  rw [C.localL2Coordinate_sobolev P k]
  exact C.sobolevJetCoordinate_weak P k z f

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem localL2_norm_sq_coordinates (s : C.LocalL2Space volume P) :
    ‖s‖^2=∑ z : P.Index × Fin r,‖C.localL2Coordinate P z.1 z.2 s‖^2 := by
  rw [← (C.localL2Embedding volume P).norm_map s,PiLp.norm_sq_eq_of_L2]
  rfl

end ANNS.SmoothBundle.CoordinateCover
