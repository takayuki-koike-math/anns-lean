module

import ANNS.ChapterI.RegularOperatorSubspace
import ANNS.ChapterI.HilbertLaplacian
import ANNS.ChapterI.NonclosedHilbertRange

/-! Reuse the proved functional analysis after supplying an actual compact
inclusion and an a priori estimate. The Sobolev/PDE realization is not supplied
by these examples. The final example checks why closed range is an extra property. -/

noncomputable section
open Set Function
open scoped InnerProductSpace

section Elliptic
open ANNS.EllipticEstimate
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j P : V →L[ℂ] H) (hj : Injective j) (hc : IsCompactOperator j)
    {C : ℝ} (hC : 0 ≤ C) (he : Estimate j P C)

example : FiniteDimensional ℂ P.ker := finiteDimensional_kernel j P hc hC he

example : IsClosed (P.range : Set H) := range_closed j P hj hc hC he

example : ∃ D : ℝ,0 < D ∧ ∀ v : V,j v ∈ (ambientKernel j P)ᗮ → ‖v‖ ≤ D*‖P v‖ :=
  complement_coercive j P hj hc hC he

example [CompleteSpace H] (hd : Dense ((realization j P).domain : Set H))
    (hs : (realization j P).adjoint=realization j P) (y : H) :
    ∃ k ∈ ambientKernel j P,∃ r ∈ P.range,k+r=y :=
  selfAdjoint_decomposition j P hj hc hC he hd hs y

end Elliptic

example : (ANNS.NonclosedRange.diagonal.toPMap ⊤).IsClosed ∧
    (ANNS.NonclosedRange.diagonal.toPMap ⊤).adjoint=ANNS.NonclosedRange.diagonal.toPMap ⊤ ∧
    ¬ IsClosed (Set.range (ANNS.NonclosedRange.diagonal.toPMap ⊤).toFun) :=
  ⟨ANNS.NonclosedRange.pmap_isClosed,ANNS.NonclosedRange.pmap_adjoint,
    ANNS.NonclosedRange.pmap_range_not_closed⟩
