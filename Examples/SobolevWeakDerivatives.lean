module

import ANNS.ChapterI.SobolevClosedJets

/-! The actual completed Sobolev inclusions and closed weak-jet graph. -/

noncomputable section
open Set Function Bundle MeasureTheory
open scoped ContDiff Manifold
open ANNS

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

-- Density alone would not justify this conclusion: it uses the weak-derivative proof.
example {k l : ℕ} (hkl : k ≤ l) (f g : C.SobolevSpace P l)
    (h : C.sobolevLower P hkl f=C.sobolevLower P hkl g) : f=g :=
  C.sobolevLower_injective P hkl h

example (k : ℕ) : DenseRange (C.sobolevToL2 P k) := C.sobolevToL2_dense P k

example (k : ℕ) (f : C.SobolevSpace P k) : ‖C.sobolevToL2 P k f‖ ≤ ‖f‖ :=
  C.sobolevToL2_norm_le P k f

-- This is the full domain-bearing operator, not just a formula on smooth functions.
example (k : ℕ) : (C.sobolevJetOperator P k).IsClosed := C.sobolevJetOperator_closed P k

example (k : ℕ) : Dense ((C.sobolevJetOperator P k).domain : Set (C.SobolevSpace P 0)) :=
  C.sobolevJetOperator_dense P k

example (k : ℕ) (z : C.SobolevJetIndex P k) (f : C.SobolevSpace P k) :
    (C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k z.1 z.2.1) f,
      C.sobolevJetCoordinate P k z f) ∈
      (WeakJets.weakDerivative volume
        ((SmoothPartials.canonicalWord z.2.2.2).map (Pi.basisFun ℝ (Fin n)))).graph :=
  C.sobolevJetCoordinate_weak_graph P k z f
