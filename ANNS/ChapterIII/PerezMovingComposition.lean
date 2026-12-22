module

public import ANNS.ChapterIII.PerezCommonOuter

/-! # ANNS III.3.23(ii). Varying analytic maps on the outer collar -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

/-- A varying argument eventually belongs to the neighbourhood on which
the outer family is controlled. -/
theorem moving_composition {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} {s t : Set ℂ}
    (hf : TendstoLocallyUniformlyOn F f atTop s)
    (hg : TendstoLocallyUniformlyOn G g atTop t)
    (cf : ContinuousOn f s) (cg : ContinuousOn g t)
    (ho : IsOpen t) (hm : MapsTo f s t) :
    TendstoLocallyUniformlyOn (fun i => G i ∘ F i) (g ∘ f) atTop s := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  have ht := hm hx
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨W,hW,hg'⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hg _ hp (f x) ht
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds ht)] at hW
  have hc := (cg.continuousAt (ho.mem_nhds ht)).preimage_mem_nhds (ball_mem_nhds _ hp)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hc)
  obtain ⟨D,hD,hf'⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hf _ (half_pos hr) x hx
  have hd := (cf x hx).preimage_mem_nhdsWithin (ball_mem_nhds _ (half_pos hr))
  refine ⟨_,inter_mem hD hd,?_⟩
  filter_upwards [hf',hg'] with i hu hv y hy
  have hy' : dist (f y) (f x) < r / 2 := mem_ball.mp hy.2
  have h1 := hs (show f y ∈ ball (f x) r from mem_ball.mpr (hy'.trans (half_lt_self hr)))
  have h2 : F i y ∈ ball (f x) r := by
    apply mem_ball.mpr
    have e := hu y hy.1
    rw [dist_comm] at e
    exact (dist_triangle _ (f y) _).trans_lt (by linarith)
  obtain ⟨h3,h4⟩ := hs h2
  have hb : dist (g (f y)) (g (f x)) < ε / 3 := mem_ball.mp h1.2
  have ha : dist (g (F i y)) (g (f x)) < ε / 3 := mem_ball.mp h4
  rw [dist_comm] at ha
  simp only [Function.comp_apply]
  exact (dist_triangle _ (g (f x)) _).trans_lt
    (by linarith [dist_triangle (g (f x)) (g (F i y)) (G i (F i y)), hv _ h3])

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
