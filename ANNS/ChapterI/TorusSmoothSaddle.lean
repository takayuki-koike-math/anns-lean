module

public import ANNS.ChapterI.TorusSmoothHandles

/-! # I.8.11. Smooth charts and inverse for the second saddle rectangle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight.Attach

open Real CircleHeight Topology
open scoped ContDiff

variable {c k : ℝ} (hc : 1 < c) (hk : k < 1) (hck : c < 3*k) (hk' : 0 < k)

def enter (k : ℝ) (t : ℝ) : Plane := -seg (-k) t
def heightCut (c k t : ℝ) := c/(enter k t).2-2
def rectangle (c k : ℝ) (x : Plane) : Angles :=
  (enter k x.1,seg (heightCut c k x.1) x.2)
def leftChart (c k : ℝ) (y : Angles) : Plane :=
  (unseg (-k) (-y.1),unseg (c/y.1.2-2) y.2)

include hk hk' in
theorem smooth_enter (t : Edge) : ContDiffAt ℝ ∞ (enter k) t.val :=
  (smooth_piece (a := -k) (by linarith) (by linarith) t).neg

include hk hk' in
theorem smooth_heightCut (c : ℝ) (t : Edge) : ContDiffAt ℝ ∞ (heightCut c k) t.val := by
  have he : 0 < (enter k t.val).2 := hk'.trans_le (entry_bound hk hk' t)
  have hs := smooth_enter hk hk' t
  unfold heightCut
  fun_prop (disch := positivity)

theorem leftChart_inverse (p : Box) :
    leftChart c k ((saddle₂ hc hk hck hk' p).1.val,(saddle₂ hc hk hck hk' p).2.val) =
      squarePoint p := by
  apply Prod.ext
  · change unseg (-k) (- -seg (-k) p.1.val) = p.1.val
    rw [neg_neg]
    exact (face_chart (a:=-k) (by linarith) (by linarith) p.1).1
  · exact (face_chart (span_lo hc hk hk' p.1) (span_hi hk hck hk' p.1) p.2).1

include hc hk hck hk' in
theorem smooth_rectangle (p : Box) :
    ContDiffAt ℝ ∞ (rectangle c k) (squarePoint p) := by
  have hh := smooth_heightCut hk hk' c p.1
  have ho : 0 < (heightCut c k p.1.val+1)/2 := by
    have h : -1 < heightCut c k p.1.val := span_lo hc hk hk' p.1
    linarith
  have hs : ContDiffAt ℝ ∞ (fun t ↦ width (heightCut c k t)) p.1.val :=
    ((hh.add contDiffAt_const).div_const _).sqrt ho.ne'
  refine (ContDiffAt.comp (squarePoint p) (f := Prod.fst) (smooth_enter hk hk' p.1)
    contDiffAt_fst).prodMk ?_
  exact (smooth_arc (seg_bound (span_lo hc hk hk' p.1) (span_hi hk hck hk' p.1) p.2)).comp
    (squarePoint p) (f := fun x : Plane ↦ x.2 * width (heightCut c k x.1))
    (contDiffAt_snd.mul (ContDiffAt.comp (squarePoint p) (f:=Prod.fst) (g:=fun t ↦ width (heightCut c k t)) hs contDiffAt_fst))

theorem smooth_leftChart (p : Box) :
    ContDiffAt ℝ ∞ (leftChart c k)
      ((saddle₂ hc hk hck hk' p).1.val,(saddle₂ hc hk hck hk' p).2.val) := by
  let y := ((saddle₂ hc hk hck hk' p).1.val,(saddle₂ hc hk hck hk' p).2.val)
  have hp : 0 < y.1.2 := hk'.trans_le (entry_bound hk hk' p.1)
  have ht : -1 < c/y.1.2-2 := span_lo hc hk hk' p.1
  have hd : ContDiffAt ℝ ∞ (fun x : Angles ↦ c/x.1.2-2) y := by
    fun_prop (disch := positivity)
  have hwd : ContDiffAt ℝ ∞ (fun x : Angles ↦ width (c/x.1.2-2)) y :=
    ((hd.add contDiffAt_const).div_const _).sqrt (by change (c/y.1.2-2+1)/2 ≠ 0; linarith)
  have h1 : (-y.1).2 < 1 := by
    change (- -seg (-k) p.1.val).2 < 1
    rw [neg_neg]
    exact (piece_le (a := -k) (by linarith) (by linarith) p.1).trans_lt (by linarith)
  have h2 : y.2.2 < 1 :=
    (piece_le (span_lo hc hk hk' p.1) (span_hi hk hck hk' p.1) p.2).trans_lt
      (span_hi hk hck hk' p.1)
  exact (((smooth_coord h1).comp y (f := fun x ↦ -x.1) contDiffAt_fst.neg).div_const _).prodMk
    (((smooth_coord h2).comp y (f := Prod.snd) contDiffAt_snd).div hwd (width_pos ht).ne')

theorem smooth_second : SmoothRectangle (coords ∘ saddle₂ hc hk hck hk') := by
  refine ⟨wrap ∘ rectangle c k,leftChart c k ∘ unwrap,fun p ↦ ⟨rfl,?_,?_,?_⟩⟩
  · rw [comp_apply,comp_apply,unwrap_coords]
    exact leftChart_inverse hc hk hck hk' p
  · exact smooth_wrap.contDiffAt.comp _ (smooth_rectangle hc hk hck hk' p)
  · apply ContDiffAt.comp _ _ (smooth_unwrap (chartProduct _).property)
    change ContDiffAt ℝ ∞ _ (unwrap (coords (saddle₂ hc hk hck hk' p)))
    rw [unwrap_coords]
    exact smooth_leftChart hc hk hck hk' p

end ANNS.TorusHeight.Attach
