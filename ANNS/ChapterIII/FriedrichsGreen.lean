module

public import ANNS.ChapterIII.FriedrichsFrame

/-! # ANNS III.2.107. Weak graph localization from the smooth frame identities -/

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

theorem Chart.system (C : Chart P S T d a) {u v w y} (hv : P.Weak u v)
    (hw : P.dual.Weak w y) :
    System d a (fun i ↦ S.dual i u) (fun j ↦ T.read j v - C.backward j u)
      (fun j ↦ T.dual j w) (fun i ↦ S.read i y - C.forward i w) := by
  constructor
  · intro j φ
    have ht : ⟪v,P.k (T.test j φ)⟫_ℂ = ⟪u,P.j (P.b (T.test j φ))⟫_ℂ := by
      rw [← inner_conj_symm,hv,inner_conj_symm]
    rw [C.target,C.transpose] at ht
    rw [inner_sub_left,ht,add_sub_cancel_left]
  · intro i φ
    have ht : ⟪y,P.j (S.test i φ)⟫_ℂ = ⟪w,P.k (P.a (S.test i φ))⟫_ℂ := by
      rw [← inner_conj_symm,show ⟪P.j (S.test i φ),y⟫_ℂ =
        ⟪P.k (P.a (S.test i φ)),w⟫_ℂ from hw _,inner_conj_symm]
    rw [C.source,C.differentiate] at ht
    rw [inner_sub_left,ht,add_sub_cancel_left]

theorem Chart.localize (C : Chart P S T d a)
    {M : F →L[ℂ] F} (he : T.resolves M) : Local P M := by
  intro w y hw u v hv ht
  have h₁ := vanishing (fun n ↦ C.system (hv n) hw)
    (fun i ↦ by simpa only [map_zero,Function.comp_def] using ((S.dual i).continuous.tendsto _).comp ht)
  have h₂ : Tendsto (fun n ↦ ∑ j,⟪C.backward j (u n),T.dual j w⟫_ℂ) atTop (𝓝 0) := by
    simpa only [map_zero,inner_zero_left,Finset.sum_const_zero,Function.comp_def] using
      tendsto_finsetSum Finset.univ fun j _ ↦
        (((C.backward j).continuous.tendsto _).comp ht).inner (𝕜 := ℂ)
          (tendsto_const_nhds (x := T.dual j w))
  simp only [inner_sub_left,Finset.sum_sub_distrib] at h₁
  simpa only [he _ _,sub_add_cancel,zero_add] using h₁.add h₂

end ANNS.ChapterIII.Friedrichs
