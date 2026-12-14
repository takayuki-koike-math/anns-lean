import ANNS.ChapterI.AdaptedFormClasses
import ANNS.ChapterI.AdaptedFormCoverChanges
import ANNS.ChapterI.ManifoldSimplexReparametrization
import ANNS.ChapterI.ManifoldChainCarriers
import ANNS.ChapterI.ManifoldPathStokes
import ANNS.ChapterI.ProperCurrentCoverChanges
import ANNS.ChapterI.SimplexPathReversal

/-! Downstream uses of I.8.19–21 on arbitrary manifolds.
The coefficient bundle in the first example is not assumed trivial.
The path examples have arbitrary manifold targets. The final example checks
the compact-source current against the actual LF current of a proper map.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
open Set Function MeasureTheory Topology TopologicalSpace Bundle
open scoped ContDiff Manifold
open ANNS ANNS.SmoothBundle

namespace ManifoldCurrentsExample

section Regular
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : AdaptedCenters (E := E) (Fin r → ℂ) B)
    {p q : ℕ} (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

example (α β : A.coefficientCover.FormClasses (Fin p) μ)
    (h : A.formClassCurrent b μ O K α=A.formClassCurrent b μ O K β) : α=β :=
  A.formClassCurrent_injective b μ O K h

end Regular

section Paths
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
open ManifoldSimplexCurrents

example (σ : NearSimplex E M 1) :
    current A (reparametrize σ SmoothSimplexCurrents.reverseInterval)=-current A σ :=
  current_reparametrize_negative A σ SmoothSimplexCurrents.reverseInterval
    (fun x _ ↦ SmoothSimplexCurrents.reverseInterval_negative x)

example (σ τ : NearSimplex E M 1) :
    chainCurrent A (Finsupp.single σ (1 : ℂ)+Finsupp.single τ (-1))=current A σ-current A τ := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [map_add,chainCurrent_single,add_apply,smul_apply]
  change (1 : ℂ)*current A σ f+(-1 : ℂ)*current A τ f=current A σ f-current A τ f
  ring

example (s : NearSimplex E M 1 →₀ ℂ) (f : SmoothForms (m := 1) A)
    (hf : ∀ y ∈ chainCarrier s,scalarForm A f y=0) : chainCurrent A s f=0 :=
  chainCurrent_vanishes_off_carrier A s f hf

end Paths

section ExactPath
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
open ManifoldSimplexCurrents

example (σ : NearSimplex E M 1) (g : M → ℂ)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g) (f : SmoothForms (m := 1) A)
    (hfg : ∀ x v,scalarForm A f x v=mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x (v 0))
    (hclosed : σ.map 1=σ.map 0) : current A σ f=0 :=
  closed_path_current_eq_zero A σ g hg f hfg hclosed

end ExactPath

section CompactSource
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N] [T2Space N] [CompactSpace N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ) (hp : IsProperMap τ)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    {J : Type*} (c : J → OpenPartialHomeomorph N V) (O : OrientedAtlasIntegral.OrientedCover c)
    (K : CompactExhaustion M)

example (f : (A.formCover (Fin m)).TestSpace K) :
    ManifoldPullback.properCurrent A τ hτ hp b μ c O K f=
      ManifoldPullback.compactCurrent A τ hτ b μ c O f.val :=
  ManifoldPullback.properCurrent_eq_compactCurrent A τ hτ hp b μ c O K f

end CompactSource
end ManifoldCurrentsExample
