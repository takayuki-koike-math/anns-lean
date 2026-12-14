module

public import ANNS.ChapterI.SobolevOrderMaps

/-! # A concrete L²-jet realization of the Sobolev completion

Every completed section has actual L² coordinates in every derivative order.
The realization is a linear isometry onto the closure of the smooth jet range.
The lower-order maps retain precisely the corresponding coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle MeasureTheory Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

def sobolevCompletedJet (k : ℕ) : C.SobolevSpace P k →ₗᵢ[ℂ] C.SobolevJetSpace P k :=
  (C.sobolevJetLM P k).extendOfIsometry (C.sobolevInclusion_dense P k)
    (fun f ↦ (C.sobolev_norm_eq P k f).symm)

theorem sobolevCompletedJet_inclusion (k : ℕ) (f : C.compatible) :
    C.sobolevCompletedJet P k (C.sobolevInclusion P k f)=C.sobolevJetLM P k f :=
  LinearMap.extendOfIsometry_eq _ _ _ f

theorem sobolevCompletedJet_injective (k : ℕ) : Injective (C.sobolevCompletedJet P k) :=
  (C.sobolevCompletedJet P k).injective

theorem sobolevCompletedJet_range (k : ℕ) :
    range (C.sobolevCompletedJet P k)=closure (range (C.sobolevJetLM P k)) := by
  apply Subset.antisymm
  · rintro _ ⟨f,rfl⟩
    refine (C.sobolevInclusion_dense P k).induction ?_
      (isClosed_closure.preimage (C.sobolevCompletedJet P k).continuous) f
    rintro _ ⟨s,rfl⟩
    rw [C.sobolevCompletedJet_inclusion P k]
    exact subset_closure (mem_range_self _)
  · apply closure_minimal
    · rintro _ ⟨s,rfl⟩
      exact ⟨C.sobolevInclusion P k s,C.sobolevCompletedJet_inclusion P k s⟩
    · exact (C.sobolevCompletedJet P k).isometry.isClosedEmbedding.isClosed_range

def sobolevJetCoordinate (k : ℕ) (z : C.SobolevJetIndex P k) :
    C.SobolevSpace P k →L[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  (PiLp.proj 2 _ z).comp (C.sobolevCompletedJet P k).toContinuousLinearMap

theorem sobolevJetCoordinate_inclusion (k : ℕ) (z : C.SobolevJetIndex P k) (f : C.compatible) :
    C.sobolevJetCoordinate P k z (C.sobolevInclusion P k f)=
      partialL2 (Pi.basisFun ℝ (Fin n)) volume z.2.2.2 (C.sobolevCoordinateLM P z.1 z.2.1 f) := by
  change C.sobolevCompletedJet P k (C.sobolevInclusion P k f) z=_
  rw [C.sobolevCompletedJet_inclusion P k]
  rfl

theorem sobolevJetCoordinate_norm_le (k : ℕ) (z : C.SobolevJetIndex P k)
    (f : C.SobolevSpace P k) : ‖C.sobolevJetCoordinate P k z f‖ ≤ ‖f‖ := by
  exact (PiLp.norm_apply_le (C.sobolevCompletedJet P k f) z).trans_eq
    ((C.sobolevCompletedJet P k).norm_map f)

theorem sobolev_norm_sq_jets (k : ℕ) (f : C.SobolevSpace P k) :
    ‖f‖^2=∑ z : C.SobolevJetIndex P k,‖C.sobolevJetCoordinate P k z f‖^2 := by
  rw [← (C.sobolevCompletedJet P k).norm_map f,PiLp.norm_sq_eq_of_L2]
  rfl

theorem sobolevJetCoordinate_lower {k l : ℕ} (hkl : k ≤ l) (z : C.SobolevJetIndex P k)
    (f : C.SobolevSpace P l) :
    C.sobolevJetCoordinate P k z (C.sobolevLower P hkl f)=
      C.sobolevJetCoordinate P l (C.sobolevIndexUp P hkl z) f := by
  refine (C.sobolevInclusion_dense P l).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) f
  rintro _ ⟨s,rfl⟩
  simp only [sobolevLower_inclusion,sobolevJetCoordinate_inclusion]
  rfl

end ANNS.SmoothBundle.CoordinateCover
