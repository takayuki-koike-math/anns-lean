module

public import ANNS.ChapterIII.PairedRealCoordinates

/-! # ANNS III.2.96. Transport of a pure complex atlas to the alternating real coordinates used in Chapter I. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas.Paired

open Complex MeasureTheory
open ANNS.OrientedAtlasIntegral

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {p q : ℕ}

variable (h : A.Pure p) (k : B.Pure q)

def coord (x : X) : OpenPartialHomeomorph X (Model p) :=
  (h.coord x).trans (join p).symm.toHomeomorph.toOpenPartialHomeomorph

theorem source (x : X) : (coord h x).source = (h.coord x).source := by
  ext z
  exact ⟨fun hz ↦ hz.1,fun hz ↦ ⟨hz,trivial⟩⟩

theorem target (x : X) : (coord h x).target = join p ⁻¹' (h.coord x).target := by
  ext z
  exact ⟨fun hz ↦ hz.2,fun hz ↦ ⟨trivial,hz⟩⟩

theorem mem (x : X) : x ∈ (coord h x).source := by rw [source]; exact h.mem x

theorem trans_mem (x y : X) {z : Model p}
    (hz : z ∈ ((coord h x).symm.trans (coord h y)).source) :
    join p z ∈ ((h.coord x).symm.trans (h.coord y)).source := ⟨hz.1.2,hz.2.1⟩

theorem transition (x y : X) :
    ⇑((coord h x).symm.trans (coord h y)) =
      (join p).symm ∘ ((h.coord x).symm.trans (h.coord y)) ∘ join p := rfl

@[instance_reducible] def charted : ChartedSpace (Model p) X where
  atlas := range (coord h)
  chartAt := coord h
  mem_chart_source := mem h
  chart_mem_atlas := fun x ↦ mem_range_self x

theorem smooth (r : ℕ∞ω) :
    letI := charted h
    IsManifold 𝓘(ℝ,Model p) r X := by
  let := charted h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have ha := (Pure.transition (h.admitted x) (h.admitted y)).forward _ (trans_mem h x y hz.1)
  have hb := (ha.contDiffAt (n := r)).restrict_scalars ℝ
  exact ((join p).symm.contDiff.contDiffAt.comp z
    (hb.comp z (join p).contDiff.contDiffAt)).contDiffWithinAt

theorem map_smooth (hf : A.Regular B F) (r : ℕ∞ω) :
    letI := charted h
    letI := k.charted
    ContMDiff 𝓘(ℝ,Model p) 𝓘(ℝ,H q) r F := by
  let := charted h
  let := k.charted
  intro x
  obtain ⟨hc,hd⟩ := (h.chart_iff k).mp (hf x)
  apply _root_.contMDiffAt_iff.mpr
  refine ⟨hc,?_⟩
  have ha := hd.contDiffAt (n := r) |>.restrict_scalars ℝ
  have he : join p ((coord h x) x) = h.coord x x := (join p).apply_symm_apply _
  rw [← he] at ha
  exact (ha.comp _ (join p).contDiff.contDiffAt).contDiffWithinAt

end Atlas.Paired

end ANNS.ChapterIII.ComplexGeometry
