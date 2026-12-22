module

public import ANNSUedaBridge.PatchStein
public import ANNSUedaBridge.CenterPresentation
public import Oka.SteinExtension

/-! # ANNS IV.1.38. Holomorphic functions on open sets in one coordinate chart. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)
namespace Shrinking
variable {p : X}

def coord (p : X) (q : U) := chartAt (ℂ × ℂ) p q.val

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem coordinate_open (h : (U : Set X) ⊆ (chartAt (ℂ × ℂ) p).source) :
    IsOpenEmbedding (coord (U := U) p) := by
  let e := chartAt (ℂ × ℂ) p
  let f (q : U) : e.source := ⟨q.val,h q.property⟩
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f e.open_source.isOpenEmbedding_subtypeVal
      U.isOpen.isOpenEmbedding_subtypeVal
  exact e.isOpenEmbedding_restrict.comp hf

theorem presentation (h : (U : Set X) ⊆ (chartAt (ℂ × ℂ) p).source) :
    Presentation (Center.functions (U : Set X)) (coord (U := U) p) := by
  let e := chartAt (ℂ × ℂ) p
  refine ⟨(coordinate_open h).isEmbedding,?_,?_,?_⟩
  · intro x
    refine ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    filter_upwards [(coordinate_open h).isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ i => Fin.elim0 i,fun _ => hz⟩
  · intro V g hg
    let D := e.source ∩ e ⁻¹' {z | AnalyticAt ℂ g z}
    have hd : IsOpen D := e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_analyticAt ℂ g)
    have hsub (q : V) : q.val.val ∈ D := ⟨h q.val.property,hg q q.property⟩
    have hh : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ e e.source := contMDiffOn_chart
    have hol : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (g ∘ e) D := by
      intro y hy
      have ha : AnalyticAt ℂ g (e y) := hy.2
      exact (((contMDiffAt_iff_contDiffAt (n := ∞)).mpr ha.contDiffAt).comp y (f := e)
        (hh.contMDiffAt (e.open_source.mem_nhds hy.1))).contMDiffWithinAt
    let r : Representative (E := ℂ × ℂ) (U : Set X) V := ⟨D,hd,hsub,g ∘ e,hol⟩
    exact ⟨representativeSection r 0,fun _ => rfl⟩
  · intro x V hx a
    let q : V := ⟨x,hx⟩
    let u : S V 0 := a
    obtain ⟨r⟩ := u.exists_nearRepresentative q
    refine ⟨r.func ∘ e.symm,
      in_coordinates (h x.property) (holNear_of_open r.isOpen r.holomorphic r.point_mem),?_⟩
    filter_upwards [(continuous_subtypeVal.continuousAt (x := x)).preimage_mem_nhds
      (r.isOpen.mem_nhds r.point_mem)] with y hy hy'
    change Center.value (U := V) ⟨y,hy'⟩ u = r.func (e.symm (e y.val))
    rw [e.left_inv (h y.property)]
    exact (Center.value_near u q r ⟨y,hy'⟩ hy).symm

end Shrinking

end
end ANNS.ChapterIV.JetTopology
