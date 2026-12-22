module

public import ANNS.ChapterIII.FriedrichsGreen

/-! # ANNS III.2.107. Frames for two operators with the same domain of tests -/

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

abbrev Join (F G : Type*) [NormedAddCommGroup F] [NormedAddCommGroup G] :=
  WithLp 2 (F × G)

def first : Join F G →L[ℂ] F :=
  (ContinuousLinearMap.fst ℂ F G).comp (prodContinuousLinearEquiv 2 ℂ F G).toContinuousLinearMap

def last : Join F G →L[ℂ] G :=
  (ContinuousLinearMap.snd ℂ F G).comp (prodContinuousLinearEquiv 2 ℂ F G).toContinuousLinearMap

def both (M : F →L[ℂ] F) (N : G →L[ℂ] G) : Join F G →L[ℂ] Join F G :=
  (prodContinuousLinearEquiv 2 ℂ F G).symm.toContinuousLinearMap.comp
    ((M.comp first).prod (N.comp last))

theorem both_apply (M : F →L[ℂ] F) (N : G →L[ℂ] G) (x : Join F G) :
    both M N x = toLp 2 (M x.ofLp.1,N x.ofLp.2) := rfl

def Frame.join (T : Frame μ J W F) (R : Frame μ L Z G) :
    Frame μ (J ⊕ L) (W × Z) (Join F G) where
  test i φ := Sum.elim (fun j ↦ (T.test j φ, 0)) (fun l ↦ (0, R.test l φ)) i
  read := Sum.elim (fun j ↦ (T.read j).comp first) (fun l ↦ (R.read l).comp last)
  dual := Sum.elim (fun j ↦ (T.dual j).comp first) (fun l ↦ (R.dual l).comp last)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Module ℂ W] [Module ℂ Z] in
theorem Frame.resolve_join {T : Frame μ J W F} {R : Frame μ L Z G}
    {M : F →L[ℂ] F} {N : G →L[ℂ] G} (ht : T.resolves M) (hr : R.resolves N) :
    (T.join R).resolves (both M N) := by
  intro x y
  rw [both_apply,WithLp.prod_inner_apply,Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (ht _ _) (hr _ _)

end ANNS.ChapterIII.Friedrichs
