module

public import ANNS.ChapterI.LocalL2SmoothComparison

/-! # Equality of the actual local L² norm and the order-zero Sobolev norm

The index bijection removes the unique order-zero multiindex. The norms
agree on actual smooth sections, with no analytic identification premise.
Completeness and smooth density in the measurable quotient are separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothFields

theorem multiIndex_zero_unique {n : ℕ} (α : SmoothPartials.MultiIndex n 0) : α=zeroIndex n := by
  apply Subtype.ext
  funext i
  change α.val i=0
  have h : α.val i ≤ ∑ j,α.val j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [α.property] at h
  exact Nat.eq_zero_of_le_zero h

end ANNS.SmoothFields

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

def sobolevZeroIndexEquiv : C.SobolevJetIndex P 0 ≃ P.Index × Fin r where
  toFun z := (z.1,z.2.1)
  invFun z := (z.1,z.2,⟨0,zeroIndex n⟩)
  left_inv := by
    rintro ⟨i,a,m,α⟩
    have hm : m=0 := by apply Fin.ext; have := m.isLt; omega
    subst m
    rw [multiIndex_zero_unique α]
  right_inv _ := rfl

theorem localL2Norm_smooth (f : C.compatible) :
    C.localL2Norm volume P (C.smoothLocalL2Class volume f)=‖C.sobolevInclusion P 0 f‖ := by
  rw [C.sobolev_norm_eq P 0]
  unfold localL2Norm
  have hs : ‖C.localL2JetLM volume P (C.smoothLocalL2Class volume f)‖^2=
      ‖C.sobolevJetLM P 0 f‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Fintype.sum_equiv (C.sobolevZeroIndexEquiv P).symm
    intro z
    change ‖C.localL2JetLM volume P (C.smoothLocalL2Class volume f) z‖^2=
      ‖partialL2 (Pi.basisFun ℝ (Fin n)) volume (zeroIndex n)
        (C.sobolevCoordinateLM P z.1 z.2 f)‖^2
    rw [C.localL2Jet_smooth volume P f z.1 z.2 (Pi.basisFun ℝ (Fin n))]
  nlinarith [norm_nonneg (C.localL2JetLM volume P (C.smoothLocalL2Class volume f)),
    norm_nonneg (C.sobolevJetLM P 0 f)]

end ANNS.SmoothBundle.CoordinateCover
