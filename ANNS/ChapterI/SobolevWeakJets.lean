module

public import ANNS.ChapterI.SobolevCompletedJets
public import ANNS.ChapterI.CompactJetDistributions

/-! # Sobolev jets are weak derivatives and the lower-order maps are injective

The completed L² coordinates obey the distributional derivative identities,
by smooth density and continuity of the distribution embedding. Consequently
the order-zero coordinates determine the whole Sobolev vector. This proves
injectivity of the actual completed order maps without an accepted PDE input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Bundle MeasureTheory Topology
open scoped ContDiff Manifold SchwartzMap

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

def sobolevZeroIndex (k : ℕ) (i : P.Index) (a : Fin r) : C.SobolevJetIndex P k :=
  (i,a,⟨0,zeroIndex n⟩)

theorem sobolevJetCoordinate_weak (k : ℕ) (z : C.SobolevJetIndex P k)
    (f : C.SobolevSpace P k) :
    Lp.toTemperedDistributionCLM ℂ volume 2 (C.sobolevJetCoordinate P k z f)=
      WeakJets.distributionWord ((canonicalWord z.2.2.2).map (Pi.basisFun ℝ (Fin n)))
        (Lp.toTemperedDistributionCLM ℂ volume 2
          (C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k z.1 z.2.1) f)) := by
  refine (C.sobolevInclusion_dense P k).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  simp only [sobolevJetCoordinate_inclusion]
  exact WeakJets.partialL2_distribution volume _ _ _

theorem sobolev_eq_of_zero_jets (k : ℕ) (f g : C.SobolevSpace P k)
    (h : ∀ i a,C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k i a) f=
      C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k i a) g) : f=g := by
  apply C.sobolevCompletedJet_injective P k
  apply PiLp.ext
  intro z
  change C.sobolevJetCoordinate P k z f=C.sobolevJetCoordinate P k z g
  apply WeakJets.lp_distribution_injective volume
  rw [C.sobolevJetCoordinate_weak P k z f,C.sobolevJetCoordinate_weak P k z g,h z.1 z.2.1]

theorem sobolevLower_injective {k l : ℕ} (hkl : k ≤ l) : Injective (C.sobolevLower P hkl) := by
  intro f g h
  apply C.sobolev_eq_of_zero_jets P l f g
  intro i a
  have H := congrArg (C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k i a)) h
  rw [C.sobolevJetCoordinate_lower P hkl,C.sobolevJetCoordinate_lower P hkl] at H
  have he : C.sobolevIndexUp P hkl (C.sobolevZeroIndex P k i a)=C.sobolevZeroIndex P l i a := by
    simp [sobolevIndexUp,sobolevZeroIndex]
  rw [he] at H
  exact H

/-- A concrete continuous inclusion into the order-zero Hilbert space. -/
def sobolevToL2 (k : ℕ) : C.SobolevSpace P k →L[ℂ] C.SobolevSpace P 0 :=
  C.sobolevLower P (Nat.zero_le k)

theorem sobolevToL2_injective (k : ℕ) : Injective (C.sobolevToL2 P k) :=
  C.sobolevLower_injective P (Nat.zero_le k)

theorem sobolevToL2_dense (k : ℕ) : DenseRange (C.sobolevToL2 P k) :=
  C.sobolevLower_dense P (Nat.zero_le k)

theorem sobolevToL2_norm_le (k : ℕ) (f : C.SobolevSpace P k) :
    ‖C.sobolevToL2 P k f‖ ≤ ‖f‖ := C.sobolevLower_norm_le P (Nat.zero_le k) f

theorem sobolevToL2_inclusion (k : ℕ) (f : C.compatible) :
    C.sobolevToL2 P k (C.sobolevInclusion P k f)=C.sobolevInclusion P 0 f :=
  C.sobolevLower_inclusion P (Nat.zero_le k) f

end ANNS.SmoothBundle.CoordinateCover
