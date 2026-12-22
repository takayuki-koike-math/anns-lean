module

public import ANNSUedaBridge.CenterFunctions
public import Oka.ChartRelations

/-! # ANNS IV.6.13. The local equation exhibits the center as an analytic subset of a coordinate chart. -/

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

def window (p : C) : Opens C :=
  ⟨Subtype.val ⁻¹' (chartAt (ℂ × ℂ) p.val).source,
    (chartAt (ℂ × ℂ) p.val).open_source.preimage continuous_subtypeVal⟩

def coord (x : window p) := chartAt (ℂ × ℂ) p.val x.val.val

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem embeds : Topology.IsEmbedding (coord p) := by
  let e := chartAt (ℂ × ℂ) p.val
  let k (x : window p) : e.source := ⟨x.val.val,x.property⟩
  have he : Topology.IsEmbedding k := by
    apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    change Topology.IsEmbedding ((Subtype.val : C → X) ∘ (Subtype.val : window p → C))
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  exact e.isOpenEmbedding_restrict.isEmbedding.comp he

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem range_iff (y : ℂ × ℂ) (hy : y ∈ (chartAt (ℂ × ℂ) p.val).target) :
    y ∈ range (coord p) ↔ (chartAt (ℂ × ℂ) p.val).symm y ∈ C := by
  let e := chartAt (ℂ × ℂ) p.val
  constructor
  · rintro ⟨x,rfl⟩
    change e.symm (e x.val.val) ∈ C
    rw [e.left_inv (show x.val.val ∈ e.source from x.property)]
    exact x.val.property
  intro h
  exact ⟨⟨⟨e.symm y,h⟩,e.map_target hy⟩,e.right_inv hy⟩

theorem analytic (A : Cover C J Ω) (x : window p) :
    Oka.Second.AnalyticSetAt (range (coord p)) (coord p x) := by
  let e := chartAt (ℂ × ℂ) p.val
  have hx : x.val.val ∈ e.source := x.property
  obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers x.val.property)
  refine ⟨1,fun _ y => A.coord i (e.symm y),
    fun _ => in_coordinates hx (holNear_of_open (A.isOpen i) (A.holomorphic i) hi),?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),
    (chart_inverse_tendsto hx).eventually (A.isOpen i |>.eventually_mem hi)] with y hy hd
  rw [range_iff p y hy]
  exact ⟨fun h _ => (A.zero_iff i _ hd).mpr h,fun h => (A.zero_iff i _ hd).mp (h 0)⟩

end Center

end
end ANNS.ChapterIV.SmoothCurve
