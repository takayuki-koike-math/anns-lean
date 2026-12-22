module

public import ANNS.ChapterIII.DualFriedrichsSymbol

/-! # ANNS III.2.107. Testing the coordinate frame conditions on smooth sections suffices -/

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

variable {P : Pair V W H F} {S : Frame μ I V H} {T : Frame μ J W F}

omit [Fintype I] in
theorem pairs_of_dense {j : V →ₗ[ℂ] H} (hj : DenseRange j)
    (hs : ∀ i φ x, ⟪j x,j (S.test i φ)⟫_ℂ = ⟪S.read i (j x),φ.toLp 2 μ⟫_ℂ) :
    S.pairs j := by
  intro i φ u
  exact hj.induction_on u (isClosed_eq (continuous_id.inner continuous_const)
    ((S.read i).continuous.inner continuous_const)) (hs i φ)

omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem resolves_of_dense {j : V →ₗ[ℂ] H} (hj : DenseRange j) {M : H →L[ℂ] H}
    (hs : ∀ x z, ⟪M (j x),j z⟫_ℂ = ∑ i,⟪S.read i (j x),S.dual i (j z)⟫_ℂ) :
    S.resolves M := by
  intro u v
  refine hj.induction_on u (isClosed_eq (M.continuous.inner continuous_const)
    (continuous_finsetSum _ fun i _ ↦ (S.read i).continuous.inner continuous_const)) ?_
  intro x
  exact hj.induction_on v (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_finsetSum _ fun i _ ↦ continuous_const.inner (S.dual i).continuous)) (hs x)

def chartOfDense (P : Pair V W H F) (S : Frame μ I V H) (T : Frame μ J W F)
    (d : D → E) (a : D → J → I → Factor E)
    (hj : DenseRange P.j) (hk : DenseRange P.k)
    (hs : S.pairs P.j) (ht : T.pairs P.k)
    (A : I → F →L[ℂ] Lp ℂ 2 μ) (B : J → H →L[ℂ] Lp ℂ 2 μ)
    (ha : ∀ i (φ : 𝓢(E,ℂ)) w,
      ⟪P.k w,P.k (P.a (S.test i φ))⟫_ℂ = ⟪A i (P.k w),φ.toLp 2 μ⟫_ℂ +
        ∑ k, ⟪∑ j, (a k j i).act (T.dual j (P.k w)),(∂_{d k} φ).toLp 2 μ⟫_ℂ)
    (hb : ∀ j (φ : 𝓢(E,ℂ)) u,
      ⟪P.j u,P.j (P.b (T.test j φ))⟫_ℂ = ⟪B j (P.j u),φ.toLp 2 μ⟫_ℂ +
        ∑ k, ⟪-(∑ i, (a k j i).bar.act (S.dual i (P.j u))),(∂_{d k} φ).toLp 2 μ⟫_ℂ) :
    Chart P S T d a where
  source := hs
  target := ht
  forward := A
  backward := B
  differentiate i φ w := hk.induction_on w
    (isClosed_eq (continuous_id.inner continuous_const) ((A i).continuous.inner continuous_const |>.add
      (continuous_finsetSum _ fun k _ ↦ (continuous_finsetSum _ fun j _ ↦
        (a k j i).act.continuous.comp (T.dual j).continuous).inner continuous_const)))
    (ha i φ)
  transpose j φ u := hj.induction_on u
    (isClosed_eq (continuous_id.inner continuous_const) ((B j).continuous.inner continuous_const |>.add
      (continuous_finsetSum _ fun k _ ↦ (continuous_finsetSum _ fun i _ ↦
        (a k j i).bar.act.continuous.comp (S.dual i).continuous).neg.inner continuous_const)))
    (hb j φ)

end ANNS.ChapterIII.Friedrichs
