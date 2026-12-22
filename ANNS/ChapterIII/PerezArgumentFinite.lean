module

public import ANNS.ChapterIII.PerezArgumentFactors
public import ANNS.ChapterIII.PerezPeriodicWinding

/-! # ANNS v1.2, III.3.27. Finite order on the compactum without assuming isolated zeros -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open scoped ENat

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {r : ℝ} {F V : ℂ → ℂ}

/-- If all germs vanished, an outer level would consist of zeros.
Connectedness lets us use the same contradiction from any infinite order. -/
theorem finite_order (hh : Exterior K h) (hc : IsConnected K)
    (ha : AnalyticOnNhd ℂ F K) (hr : 1 < r)
    (hn : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → F (h z) ≠ 0) :
    ∀ x ∈ K, analyticOrderAt F x ≠ ⊤ := by
  intro x hx he
  have sub : K ⊆ interior {w | F w = 0} := by
    intro y hy
    apply mem_interior_iff_mem_nhds.mpr
    apply analyticOrderAt_eq_top.mp
    by_contra e
    exact ha.analyticOrderAt_ne_top_of_isPreconnected hc.isPreconnected hy hx e he
  obtain ⟨d,hd,ho⟩ := hh.outer_collar isOpen_interior sub
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr hd)
  have hl := ring_outside hs 0
  have hu := (ring_norm hs 0).trans_lt hs'
  exact hn _ hl (lt_min_iff.mp hu).1 (interior_subset (ho _ hl (lt_min_iff.mp hu).2))

def delta (F : ℂ → ℂ) (x : ℂ) := F x - x

theorem delta_analytic (ha : AnalyticOnNhd ℂ F K) : AnalyticOnNhd ℂ (delta F) K :=
  fun z hz ↦ (ha z hz).sub analyticAt_id

theorem Outer.finite (o : Outer h F V r) (hh : Exterior K h)
    (hc : IsConnected K) (ha : AnalyticOnNhd ℂ F K) :
    ∀ x ∈ K, analyticOrderAt (delta F) x ≠ ⊤ :=
  finite_order hh hc (delta_analytic ha) o.wide (fun _ ↦ o.image_moved hh)

end ANNS.ChapterIII.Dynamics.Perez.Periodic
