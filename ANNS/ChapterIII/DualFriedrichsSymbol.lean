module

public import ANNS.ChapterIII.PairedSymbol

/-! # ANNS III.2.107. The formal adjoint has the negative conjugate transpose symbol -/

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

def Factor.opposite (a : Factor E) : Factor E where
  val x := -conj (a.val x)
  smooth := a.bar.smooth.neg
  compact := a.bar.compact.neg

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Factor.opposite_act (a : Factor E) (f : Lp ℂ 2 μ) :
    a.opposite.act f = -a.bar.act f := by
  apply Lp.ext
  filter_upwards [a.opposite.act_ae f,a.bar.act_ae f,Lp.coeFn_neg (a.bar.act f)] with x hx hy hz
  rw [hx,hz,Pi.neg_apply,hy]
  exact neg_mul _ _

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Factor.opposite_bar_act (a : Factor E) (f : Lp ℂ 2 μ) :
    a.opposite.bar.act f = -a.act f := by
  apply Lp.ext
  filter_upwards [a.opposite.bar.act_ae f,a.act_ae f,Lp.coeFn_neg (a.act f)] with x hx hy hz
  rw [hx,hz,Pi.neg_apply,hy]
  simp only [opposite,bar,map_neg,starRingEnd_self_apply,neg_mul]

variable {P : Pair V W H F} {S : Frame μ I V H} {T : Frame μ J W F}
def Chart.dual (C : Chart P S T d a) : Chart P.dual T S d
    (fun k i j ↦ (a k j i).opposite) where
  source := C.target
  target := C.source
  forward := C.backward
  backward := C.forward
  differentiate j φ u := by
    simp only [Factor.opposite_act,Finset.sum_neg_distrib]
    exact C.transpose j φ u
  transpose i φ w := by
    simp only [Factor.opposite_bar_act,Finset.sum_neg_distrib,neg_neg]
    exact C.differentiate i φ w

end ANNS.ChapterIII.Friedrichs
