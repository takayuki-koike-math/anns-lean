module

public import ANNS.ChapterIII.PairedFrame

/-! # ANNS III.2.107. Combining two smooth first-order equations without a domain assumption -/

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

variable {P : Pair V W H F} {Q : Pair V Z H G}
    {S : Frame μ I V H} {T : Frame μ J W F} {R : Frame μ L Z G}
    {b : D → L → I → Factor E}

def Chart.join (C : Chart P S T d a) (B : Chart Q S R d b) (hj : Q.j = P.j) :
    Chart (P.joint Q hj) S (T.join R) d (fun k ↦ Sum.elim (a k) (b k)) where
  source := C.source
  target := by
    intro j φ w
    cases j with
    | inl j =>
      change ⟪w,toLp 2 (P.k (T.test j φ),Q.k 0)⟫_ℂ = ⟪T.read j w.ofLp.1,φ.toLp 2 μ⟫_ℂ
      rw [WithLp.prod_inner_apply]
      change ⟪w.ofLp.1,P.k (T.test j φ)⟫_ℂ + ⟪w.ofLp.2,Q.k 0⟫_ℂ = _
      rw [map_zero,inner_zero_right,add_zero,C.target]
    | inr l =>
      change ⟪w,toLp 2 (P.k 0,Q.k (R.test l φ))⟫_ℂ = ⟪R.read l w.ofLp.2,φ.toLp 2 μ⟫_ℂ
      rw [WithLp.prod_inner_apply]
      change ⟪w.ofLp.1,P.k 0⟫_ℂ + ⟪w.ofLp.2,Q.k (R.test l φ)⟫_ℂ = _
      rw [map_zero,inner_zero_right,zero_add,B.target]
  forward i := (C.forward i).comp first + (B.forward i).comp last
  backward := Sum.elim C.backward B.backward
  differentiate := by
    intro i φ w
    change ⟪w,toLp 2 (P.k (P.a (S.test i φ)),Q.k (Q.a (S.test i φ)))⟫_ℂ = _
    rw [WithLp.prod_inner_apply]
    change ⟪w.ofLp.1,P.k (P.a (S.test i φ))⟫_ℂ +
      ⟪w.ofLp.2,Q.k (Q.a (S.test i φ))⟫_ℂ = _
    simp only [C.differentiate,B.differentiate,add_apply,
      ContinuousLinearMap.comp_apply,Fintype.sum_sum_type,inner_add_left,Finset.sum_add_distrib]
    rw [add_add_add_comm]
    rfl
  transpose := by
    intro j φ u
    cases j with
    | inl j =>
      change ⟪u,P.j (P.b (T.test j φ) + Q.b 0)⟫_ℂ = _
      rw [map_zero,add_zero]
      exact C.transpose j φ u
    | inr l =>
      change ⟪u,P.j (P.b 0 + Q.b (R.test l φ))⟫_ℂ = _
      rw [map_zero,zero_add,← hj]
      exact B.transpose l φ u

end ANNS.ChapterIII.Friedrichs
