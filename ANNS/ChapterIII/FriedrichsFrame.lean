module

public import ANNS.ChapterIII.GraphLocalization

/-! # ANNS III.2.107. Compact frame probes and their first-order symbols -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


open GraphCore WithLp

variable {V W Z H F G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {I J L D : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype D]
    {d : D → E} {a : D → J → I → Factor E}

/-- Local readout against a family and against its dual. The cutoffs and
the density of the metric can be incorporated into the two families. -/
structure Frame (μ : Measure E) (I V H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  test : I → 𝓢(E,ℂ) → V
  read : I → H →L[ℂ] Lp ℂ 2 μ
  dual : I → H →L[ℂ] Lp ℂ 2 μ

def Frame.pairs (S : Frame μ I V H) (j : V →ₗ[ℂ] H) : Prop :=
  ∀ i φ u, ⟪u,j (S.test i φ)⟫_ℂ = ⟪S.read i u,φ.toLp 2 μ⟫_ℂ

def Frame.resolves (S : Frame μ I V H) (M : H →L[ℂ] H) : Prop :=
  ∀ u y, ⟪M u,y⟫_ℂ = ∑ i,⟪S.read i u,S.dual i y⟫_ℂ

/-- All identities are tested on smooth probes. In particular there is
no regularization claim in these data. -/
structure Chart (P : Pair V W H F) (S : Frame μ I V H) (T : Frame μ J W F)
    (d : D → E) (a : D → J → I → Factor E) where
  source : S.pairs P.j
  target : T.pairs P.k
  forward : I → F →L[ℂ] Lp ℂ 2 μ
  backward : J → H →L[ℂ] Lp ℂ 2 μ
  differentiate : ∀ i (φ : 𝓢(E,ℂ)) w,
    ⟪w,P.k (P.a (S.test i φ))⟫_ℂ = ⟪forward i w,φ.toLp 2 μ⟫_ℂ +
      ∑ k, ⟪∑ j, (a k j i).act (T.dual j w),(∂_{d k} φ).toLp 2 μ⟫_ℂ
  transpose : ∀ j (φ : 𝓢(E,ℂ)) u,
    ⟪u,P.j (P.b (T.test j φ))⟫_ℂ = ⟪backward j u,φ.toLp 2 μ⟫_ℂ +
      ∑ k, ⟪-(∑ i, (a k j i).bar.act (S.dual i u)),(∂_{d k} φ).toLp 2 μ⟫_ℂ

end ANNS.ChapterIII.Friedrichs
