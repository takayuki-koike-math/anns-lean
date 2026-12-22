module

public import ANNS.ChapterIII.WeierstrassBallBump

/-! # A continuous weighted coordinate map for one chart ball

The first coordinate records the weight, so the other coordinates recover
the chart wherever the weight is nonzero. On the boundary the analytic
formula vanishes and agrees with the extension by zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Filter Topology
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Underlying ComplexTangent

variable {X : Type} [TopologicalSpace X] {C : X → Chart X} {n : ℕ} {U : Set X}

theorem CoordinateBall.component (h : CoordinateBall C U) (ha : RealAtlas C n) (ho : IsOpen U) :
    ∃ (p : X) (b : X → ℝ) (f : X → ℝ × H (C p).dim),
      closure U ⊆ (C p).e.source ∧ (∀ y ∈ U, b y ≠ 0) ∧ Continuous f ∧
      (∀ y ∈ U, f y = (b y,b y • (C p).e y)) ∧ (∀ y, y ∉ U → f y = 0) ∧
      (∀ x ∈ closure U, AnalyticAt ℝ (fun z =>
        (b ((C x).e.symm z), b ((C x).e.symm z) • (C p).e ((C x).e.symm z))) ((C x).e x)) := by
  obtain ⟨p,b,hs,hb,hz,hc,ht⟩ := h.bump ha ho
  let g (y : X) := (b y,b y • (C p).e y)
  let f (y : X) := if y ∈ U then g y else 0
  have hin (y : X) (hy : y ∈ U) : f y = g y := ite_eq_left hy
  have hoff (y : X) (hy : y ∉ U) : f y = 0 := ite_eq_right hy
  refine ⟨p,b,f,hs,hb,?_,hin,hoff,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ closure U
    · have hg : ContinuousAt g x :=
        (hc x hx).prodMk ((hc x hx).smul ((C p).e.continuousAt (hs hx)))
      by_cases hu : x ∈ U
      · apply hg.congr
        filter_upwards [ho.mem_nhds hu] with y hy
        exact (hin y hy).symm
      have h0 : g x = 0 := by
        change (b x,b x • (C p).e x) = (0,0)
        rw [hz x hx hu,zero_smul]
      change Tendsto f (𝓝 x) (𝓝 (f x))
      rw [hoff x hu,← h0]
      intro S hS
      change f ⁻¹' S ∈ 𝓝 x
      have hn : g ⁻¹' S ∈ 𝓝 x := hg hS
      have hzero : (0 : ℝ × H (C p).dim) ∈ S := h0 ▸ mem_of_mem_nhds hS
      filter_upwards [hn] with y hy
      change f y ∈ S
      by_cases hy' : y ∈ U
      · rw [hin y hy']
        exact hy
      rw [hoff y hy']
      exact hzero
    have hn : (closure U)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
    apply (continuousAt_const (y := (0 : ℝ × H (C p).dim))).congr
    filter_upwards [hn] with y hy
    exact (hoff y (fun h' => hy (subset_closure h'))).symm
  intro x hx
  have he := ha.2.2 x p x (ha.2.1 x) (hs hx)
  exact (ht x hx).prod ((ht x hx).smul he)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
