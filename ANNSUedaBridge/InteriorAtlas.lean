module

public import ANNSUedaBridge.CenterAtlas
public import Oka.ConvexUniqueness

/-! # ANNS IV.6.14. An analytic atlas for the zero jets on an arbitrary open set. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open scoped ContDiff Manifold
open ANNS.ChapterIV.SmoothCurve
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X}


open Line.InfinitesimalLayer
namespace Center.OpenSite
open Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)

variable (p : C) (ho : IsOpen C)


omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
include ho in
theorem analytic_window (x : window p) :
    Oka.Second.AnalyticSetAt (range (coord p)) (coord p x) := by
  let e := chartAt (ℂ × ℂ) p.val
  have hx : x.val.val ∈ e.source := x.property
  have ht : e x.val.val ∈ e.target := e.map_source hx
  have ht' : ContinuousAt e.symm (e x.val.val) := e.symm.continuousAt ht
  have hs : e.symm (e x.val.val) ∈ C := by rw [e.left_inv hx]; exact x.val.property
  refine ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  filter_upwards [e.open_target.mem_nhds ht,ht'.preimage_mem_nhds (ho.mem_nhds hs)] with z hz hz'
  exact ⟨fun _ i => Fin.elim0 i,fun _ => (range_iff p z hz).mpr hz'⟩

include ho in
theorem presentation :
    Presentation (Oka.Grauert.onOpen (functions C) (window p)) (coord p) := by
  let e := chartAt (ℂ × ℂ) p.val
  refine ⟨embeds p,analytic_window p ho,?_,?_⟩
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

include ho in
theorem embeddings : Oka.Grauert.LocalEmbeddings (functions C) := by
  intro x
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  exact ⟨window x,mem_chart_source _ _,2,_,Oka.Grauert.presentation_equiv (presentation x ho) e.symm⟩

end Center.OpenSite
end
end ANNS.ChapterIV.JetTopology
