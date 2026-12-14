module

public import ANNS.ChapterI.LineDifference

/-! # I.7.37 · independence of the triangulation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CousinData TopologicalSpace
universe u
variable {X ι : Type u} [TopologicalSpace X]
open SimplicialStars CousinData
variable {τ : Type u}

theorem unique_class (T : Triangulation X ι) (T' : Triangulation X τ)
    {a : Data (stars T)} {b : Data (stars T')} {n : Cycles (stars T)} {n' : Cycles (stars T')}
    {c c' : IntegralH2 X}
    (ha : Rep a n) (hb : Rep b n') (h : a.ordinary = b.ordinary)
    (hc : T.ordinaryAbelianCechEquiv ℤ 2 c = toH n)
    (hc' : T'.ordinaryAbelianCechEquiv ℤ 2 c' = toH n') : c = c' := by
  obtain ⟨W,l,r,ho,hw,⟨d⟩⟩ := common ha hb h
  obtain ⟨z,hz,ez⟩ := refined_repr T n c hc l
  obtain ⟨w,hw',ew⟩ := refined_repr T' n' c' hc' r
  apply toTotal_injective ho hw
  rw [ez,ew]
  exact total_equal hz hw' d.prim d.prim_closed d.prim_delta

theorem independent (T : Triangulation X ι) (T' : Triangulation X τ) :
    remark_I_7_37 T = remark_I_7_37 T' := by
  let := metric_of_triangulation T
  apply Equiv.ext
  intro A
  obtain ⟨n,a,ha,r⟩ := represent (stars T) (mini_exercise_7_26 X ℂˣ ℂ A)
  obtain ⟨n',b,hb,r'⟩ := represent (stars T') (mini_exercise_7_26 X ℂˣ ℂ A)
  exact unique_class T T' r r' (ha.trans hb.symm) (remark_I_7_37_apply T A ha.symm r)
    (remark_I_7_37_apply T' A hb.symm r')

def firstChern (h : Triangulable X) : Lines X ≃ IntegralH2 X :=
  remark_I_7_37 h.choose_spec.some

theorem firstChern_eq (h : Triangulable X) (T : Triangulation X ι) :
    firstChern h = remark_I_7_37 T := independent _ _

end ANNS.LineClass
