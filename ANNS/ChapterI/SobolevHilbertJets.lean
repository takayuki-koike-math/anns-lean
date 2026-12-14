module

public import ANNS.ChapterI.SobolevCoordinateJets
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! # The actual Sobolev Hilbert completion for a fixed square partition

The finite L² jet map contains precisely one entry for every local coefficient
and canonical multiindex of order at most k. Its injectivity is proved. Its
range is the original space of smooth sections with the induced Sobolev inner
product, and its completion is a Hilbert space with dense smooth sections.

Independence of the atlas and square partition is a separate comparison theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Set Function Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source)) (k : ℕ)

abbrev SobolevJetIndex := P.Index × Fin r × (Σ m : Fin (k+1),MultiIndex n m.val)

abbrev SobolevJetSpace := PiLp 2 (fun _ : C.SobolevJetIndex P k ↦ Lp ℂ 2 (volume : Measure (Fin n → ℝ)))

def sobolevJetLM : C.compatible →ₗ[ℂ] C.SobolevJetSpace P k :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    (LinearMap.pi fun z : C.SobolevJetIndex P k ↦
      (partialL2 (Pi.basisFun ℝ (Fin n)) volume z.2.2.2).comp (C.sobolevCoordinateLM P z.1 z.2.1))

theorem sobolevJet_apply (f : C.compatible) (z : C.SobolevJetIndex P k) :
    C.sobolevJetLM P k f z=
      partialL2 (Pi.basisFun ℝ (Fin n)) volume z.2.2.2 (C.sobolevCoordinateLM P z.1 z.2.1 f) := rfl

theorem sobolevJet_injective : Injective (C.sobolevJetLM P k) := by
  intro f g h
  apply C.sobolevCoordinate_injective P
  funext i a
  apply partialL2_zero_injective (Pi.basisFun ℝ (Fin n)) volume
  exact congrArg (fun z : C.SobolevJetSpace P k ↦ z (i,a,⟨0,zeroIndex n⟩)) h

abbrev SobolevPreHilbert := LinearMap.range (C.sobolevJetLM P k)

def sobolevSection : C.compatible →ₗ[ℂ] C.SobolevPreHilbert P k :=
  (C.sobolevJetLM P k).rangeRestrict

theorem sobolevSection_bijective : Bijective (C.sobolevSection P k) := by
  refine ⟨fun f g h ↦ C.sobolevJet_injective P k (congrArg Subtype.val h),?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨f,rfl⟩ := hx
  exact ⟨f,rfl⟩

abbrev SobolevSpace := UniformSpace.Completion (C.SobolevPreHilbert P k)

def sobolevInclusion : C.compatible →ₗ[ℂ] C.SobolevSpace P k :=
  (UniformSpace.Completion.toComplₗᵢ : C.SobolevPreHilbert P k →ₗᵢ[ℂ] C.SobolevSpace P k).toLinearMap.comp
    (C.sobolevSection P k)

theorem sobolevInclusion_injective : Injective (C.sobolevInclusion P k) :=
  (UniformSpace.Completion.toComplₗᵢ : C.SobolevPreHilbert P k →ₗᵢ[ℂ] C.SobolevSpace P k).injective.comp
    (C.sobolevSection_bijective P k).1

theorem sobolevInclusion_dense : DenseRange (C.sobolevInclusion P k) := by
  have he : range (C.sobolevInclusion P k)=
      range ((↑) : C.SobolevPreHilbert P k → C.SobolevSpace P k) := by
    change range (((↑) : C.SobolevPreHilbert P k → C.SobolevSpace P k) ∘ C.sobolevSection P k)=_
    rw [range_comp,(C.sobolevSection_bijective P k).2.range_eq,image_univ]
  change Dense (range (C.sobolevInclusion P k))
  rw [he]
  exact UniformSpace.Completion.denseRange_coe

theorem sobolev_norm_eq (f : C.compatible) :
    ‖C.sobolevInclusion P k f‖=‖C.sobolevJetLM P k f‖ :=
  (UniformSpace.Completion.toComplₗᵢ : C.SobolevPreHilbert P k →ₗᵢ[ℂ] C.SobolevSpace P k).norm_map _

theorem sobolev_inner_integral (f g : C.compatible) :
    inner ℂ (C.sobolevInclusion P k f) (C.sobolevInclusion P k g)=
      ∑ z : C.SobolevJetIndex P k,∫ x : Fin n → ℝ,
        inner ℂ (coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2.2.2 (C.sobolevCoordinate P f z.1 z.2.1) x)
          (coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2.2.2 (C.sobolevCoordinate P g z.1 z.2.1) x) := by
  change inner ℂ ((C.sobolevSection P k f : C.SobolevPreHilbert P k) : C.SobolevSpace P k)
    ((C.sobolevSection P k g : C.SobolevPreHilbert P k) : C.SobolevSpace P k)=_
  rw [UniformSpace.Completion.inner_coe]
  change inner ℂ (C.sobolevJetLM P k f) (C.sobolevJetLM P k g)=_
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [partialL2_ae (Pi.basisFun ℝ (Fin n)) volume z.2.2.2
    (C.sobolevCoordinateLM P z.1 z.2.1 f),
    partialL2_ae (Pi.basisFun ℝ (Fin n)) volume z.2.2.2
    (C.sobolevCoordinateLM P z.1 z.2.1 g)] with x hf hg
  rw [show C.sobolevJetLM P k f z x=_ from hf,show C.sobolevJetLM P k g z x=_ from hg]
  rfl

end ANNS.SmoothBundle.CoordinateCover
