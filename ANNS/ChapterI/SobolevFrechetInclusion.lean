module

public import ANNS.ChapterI.SobolevFrechetLocalization

/-! # The native smooth-section topology continuously embeds into every W^k

Order-zero L² localization is continuous by a proved compact integral bound.
The weak derivative identities make those zero jets determine every Sobolev
vector. They detect a closed graph for the original smooth inclusion, and
the Frechet closed graph theorem gives its continuity in every order.
No general Rellich or Sobolev embedding assertion is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

theorem sobolevInclusion_continuous (k : ℕ) : Continuous (C.sobolevInclusion P k) := by
  let : ContinuousSMul ℝ (C.SobolevSpace P k) := IsScalarTower.continuousSMul ℂ
  apply FrechetClosedGraph.continuous_of_graph_closed ((C.sobolevInclusion P k).restrictScalars ℝ)
  have hc : IsClosed {z : C.compatible × C.SobolevSpace P k |
      ∀ i a,C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k i a) z.2=
        C.sobolevZeroCoordinate P i a z.1} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun a ↦ isClosed_eq
      ((C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k i a)).continuous.comp continuous_snd)
      ((C.sobolevZeroCoordinate P i a).continuous.comp continuous_fst)
  convert hc using 1
  ext z
  change (z.2=C.sobolevInclusion P k z.1) ↔ ∀ i a,
    C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k i a) z.2=C.sobolevZeroCoordinate P i a z.1
  constructor
  · intro h i a
    rw [h,C.sobolevJetCoordinate_inclusion]
    rfl
  · intro h
    apply C.sobolev_eq_of_zero_jets P k
    intro i a
    rw [C.sobolevJetCoordinate_inclusion]
    exact h i a

def sobolevInclusionCLM (k : ℕ) : C.compatible →L[ℂ] C.SobolevSpace P k :=
  ⟨C.sobolevInclusion P k,C.sobolevInclusion_continuous P k⟩

theorem sobolevInclusionCLM_injective (k : ℕ) : Injective (C.sobolevInclusionCLM P k) :=
  C.sobolevInclusion_injective P k

theorem sobolevInclusionCLM_dense (k : ℕ) : DenseRange (C.sobolevInclusionCLM P k) :=
  C.sobolevInclusion_dense P k

end ANNS.SmoothBundle.CoordinateCover
