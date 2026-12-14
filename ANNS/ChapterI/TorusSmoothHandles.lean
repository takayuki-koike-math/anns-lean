module

public import ANNS.ChapterI.TorusAttachingMaps
public import ANNS.ChapterI.TorusLastHandle
public import ANNS.ChapterI.TorusHandleBases

/-! # I.8.11. Smooth ambient charts for the actual handle embeddings -/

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

abbrev Plane := ℝ × ℝ
abbrev Angles := Plane × Plane

def wrap (p : Angles) : Space :=
  ((2+p.2.2)*p.1.2,(2+p.2.2)*p.1.1,p.2.1)

def unwrap (x : Space) : Angles :=
  ((x.2.1 / radial x,x.1 / radial x),(x.2.2,radial x-2))

theorem smooth_wrap : ContDiff ℝ ∞ wrap := by unfold wrap; fun_prop

theorem unwrap_coords (p : Pairs) : unwrap (coords p) = (p.1.val,p.2.val) := by
  have hp : 0 < peak p.2 := by linarith [(peak_bounds p.2).1]
  have hr : radial (coords p) = peak p.2 := by
    change √((peak p.2*p.1.val.2)^2+(peak p.2*p.1.val.1)^2) = _
    have he : p.1.val.1^2+p.1.val.2^2 = 1 := p.1.property
    rw [mul_pow,mul_pow,← mul_add,add_comm (_^2) (_^2),he,mul_one,sqrt_sq hp.le]
  rw [unwrap,hr]
  change ((peak p.2*p.1.val.1 / peak p.2,peak p.2*p.1.val.2 / peak p.2),
    (p.2.val.1,2+p.2.val.2-2)) = _
  rw [mul_div_cancel_left₀ _ hp.ne',mul_div_cancel_left₀ _ hp.ne',add_sub_cancel_left]

theorem smooth_unwrap {x : Space} (hx : x ∈ torus) : ContDiffAt ℝ ∞ unwrap x := by
  have hp : 0 < radial x := by linarith [(radius_bounds hx).1]
  have hr : ContDiffAt ℝ ∞ radial x := by
    obtain ⟨p,rfl⟩ := hx
    exact smooth_radial _
  unfold unwrap
  fun_prop (disch := positivity)

def squarePoint (p : Box) := (p.1.val,p.2.val)

/-- The handle extends smoothly around every point of the closed square,
with an ambient smooth inverse on the image, including all four corners. -/
def SmoothRectangle (f : Box → Space) : Prop :=
  ∃ (g : Plane → Space) (u : Space → Plane), ∀ p : Box,
    g (squarePoint p) = f p ∧ u (f p) = squarePoint p ∧
    ContDiffAt ℝ ∞ g (squarePoint p) ∧ ContDiffAt ℝ ∞ u (f p)

theorem smooth_first : SmoothRectangle (coords ∘ saddle₁) := by
  let g : Plane → Angles := Prod.map (seg 0) (seg 0)
  let u : Angles → Plane := Prod.map (unseg 0) (unseg 0)
  refine ⟨wrap ∘ g,u ∘ unwrap,fun p ↦ ⟨rfl,?_,?_,?_⟩⟩
  all_goals
    obtain ⟨e,h,d⟩ := face_chart (a:=0) (by norm_num) (by norm_num) p.1
    obtain ⟨e',h',d'⟩ := face_chart (a:=0) (by norm_num) (by norm_num) p.2
  · rw [comp_apply,comp_apply,unwrap_coords]
    exact Prod.ext e e'
  · apply smooth_wrap.contDiffAt.comp
    exact (ContDiffAt.comp (squarePoint p) (f:=Prod.fst) h contDiffAt_fst).prodMk
      (ContDiffAt.comp (squarePoint p) (f:=Prod.snd) h' contDiffAt_snd)
  · apply ContDiffAt.comp _ _ (smooth_unwrap (chartProduct _).property)
    change ContDiffAt ℝ ∞ u (unwrap (coords (saddle₁ p)))
    rw [unwrap_coords]
    let y := ((saddle₁ p).1.val,(saddle₁ p).2.val)
    exact (ContDiffAt.comp y (f:=Prod.fst) d contDiffAt_fst).prodMk
      (ContDiffAt.comp y (f:=Prod.snd) d' contDiffAt_snd)

theorem smooth_last {c : ℝ} (hc : 1 < c) (p : planar (3-c)) :
    (toCap ∘ reflect) (lid c p) = p.val ∧
    ContDiffAt ℝ ∞ (reflect ∘ fromCap) p.val ∧
    ContDiffAt ℝ ∞ (toCap ∘ reflect) (lid c p) := by
  have h : p.val.1^2+p.val.2^2 ≤ 3-c := p.property
  have hm : p.val.1^2+p.val.2^2 < 2 := by linarith
  have hr : ContDiff ℝ ∞ reflect := by unfold reflect; fun_prop
  have he : reflect (lid c p) = fromCap p.val := by simp [lid,reflect]
  refine ⟨?_,hr.contDiffAt.comp _ (smooth_fromCap hm),?_⟩
  · rw [comp_apply,he]
    exact (cap_recover _ hm).2
  · apply ContDiffAt.comp _ _ hr.contDiffAt
    apply smooth_toCap
    rw [he]
    exact ⟨(cap_recover _ hm).1,by rw [cap_height]; linarith⟩

end ANNS.TorusHeight.Attach
