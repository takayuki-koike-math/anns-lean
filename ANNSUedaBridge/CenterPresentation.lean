module

public import ANNSUedaBridge.CenterChart

/-! # ANNS IV.6.13. The restricted charts recover all reduced germs in both directions. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Line.InfinitesimalLayer
namespace Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)

variable (p : C)

theorem presentation (A : Cover C J Ω) :
    Presentation (Oka.Grauert.onOpen (functions C) (window p)) (coord p) := by
  let e := chartAt (ℂ × ℂ) p.val
  refine ⟨embeds p,analytic p A,?_,?_⟩
  · intro V g hg
    let W := Open.up (window p) V
    let D := e.source ∩ e ⁻¹' {z | AnalyticAt ℂ g z}
    have hd : IsOpen D := e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_analyticAt ℂ g)
    have hsub (q : W) : q.val.val ∈ D := by
      obtain ⟨x,hx,he⟩ := q.property
      rw [← he]
      exact ⟨x.property,hg x hx⟩
    have hh : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ e e.source := contMDiffOn_chart
    have hol : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (g ∘ e) D := by
      intro y hy
      have ha : AnalyticAt ℂ g (e y) := hy.2
      exact (((contMDiffAt_iff_contDiffAt (n := ∞)).mpr ha.contDiffAt).comp y (f := e)
        (hh.contMDiffAt (e.open_source.mem_nhds hy.1))).contMDiffWithinAt
    let r : Representative (E := ℂ × ℂ) C W := ⟨D,hd,hsub,g ∘ e,hol⟩
    exact ⟨representativeSection r 0,fun _ => rfl⟩
  · intro x V hx a
    let W := Open.up (window p) V
    let q : W := ⟨x.val,(Open.up_mem _ x).mpr hx⟩
    let u : S W 0 := a
    obtain ⟨r⟩ := u.exists_nearRepresentative q
    have hsrc : x.val.val ∈ e.source := x.property
    refine ⟨r.func ∘ e.symm,
      in_coordinates hsrc (holNear_of_open r.isOpen r.holomorphic r.point_mem),?_⟩
    have ht : Continuous (fun z : window p => z.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    filter_upwards [(ht.continuousAt (x := x)).preimage_mem_nhds
      (r.isOpen.mem_nhds r.point_mem)] with y hy hy'
    change value (U := W) ⟨y.val,(Open.up_mem _ y).mpr hy'⟩ u =
      r.func (e.symm (e y.val.val))
    rw [e.left_inv (show y.val.val ∈ e.source from y.property)]
    exact (value_near u q r ⟨y.val,(Open.up_mem _ y).mpr hy'⟩ hy).symm

end Center

end
end ANNS.ChapterIV.SmoothCurve
