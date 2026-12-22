module

public import ANNS.ChapterIII.LelongHomogeneity

/-! # ANNS III.2.103. Sum of attained logarithmic bounds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

theorem Rate.add (hu : Rate u x b) (hv : Rate v x c) : Rate (u+v) x (b+c) := by
  obtain ⟨M,hM⟩ := hu
  obtain ⟨N,hN⟩ := hv
  refine ⟨M+N,?_⟩
  filter_upwards [hM,hN] with y hy hy'
  refine (add_le_add hy hy').trans_eq ?_
  rw [← WithBot.coe_add,add_mul]
  congr 1
  ring

theorem sum_lower [NormedSpace ℂ E] [Nontrivial E] (hu : Valid u x)
    (hv : Valid v x) (hs : Valid (u+v) x) :
    number u x + number v x ≤ number (u+v) x :=
  hs.iff.mp (hu.attained.add hv.attained)

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
