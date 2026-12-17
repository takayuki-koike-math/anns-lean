module

public import ANNS.ChapterIII.PatchingTopology

/-! # ANNS III.2.15. The atlas on a patched space and regularity of both directions. -/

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

namespace Patching

open Atlas

variable {M ι : Type}

namespace Cover

variable (D : Cover M ι)

def choice (z : D.space) := (D.cover z).choose

theorem mem (z : D.space) : z ∈ (D.window (D.choice z)).source :=
  (D.cover z).choose_spec

def chartIn (i : ι) (z : D.space) : Chart D.space :=
  let a := (D.patch i).atlas.chart (D.window i z)
  ⟨a.dim,(D.window i).trans a.e⟩

theorem change {i j : ι} {z a b : D.space}
    (hi : z ∈ (D.chartIn i a).e.source) (hj : z ∈ (D.chartIn j b).e.source) :
    Chart.RegularAt (D.chartIn i a) (D.chartIn j b) id z := by
  let f := D.window j ∘ (D.window i).symm
  have hh : (D.patch i).atlas.RegularAt (D.patch j).atlas f (D.window i z) :=
    (D.compat i j _ ((D.window i).map_source hi.1) (by
      change (D.window i).symm (D.window i z) ∈ (D.window j).source
      rw [(D.window i).left_inv hi.1]; exact hj.1)).2
  have hk : f (D.window i z) ∈ ((D.patch j).atlas.chart (D.window j b)).e.source := by
    rw [show f (D.window i z) = D.window j z from congrArg _ ((D.window i).left_inv hi.1)]
    exact hj.2
  have hr := (Atlas.coordinates ((D.patch i).atlas.admits_chart (D.window i a))
    ((D.patch j).atlas.admits_chart (D.window j b)) (x := D.window i z) (F := f) hi.2 hk).mp hh
  exact ⟨continuousAt_id,hr.2⟩

def atlas : Atlas D.space where
  chart z := D.chartIn (D.choice z) z
  mem z := ⟨D.mem z,(D.patch (D.choice z)).atlas.mem _⟩
  transition _ _ _ hi hj := D.change hi hj

theorem forward {i : ι} {z : D.space} (hz : z ∈ (D.window i).source) :
    D.atlas.RegularAt (D.patch i).atlas (D.window i) z := by
  let j := D.choice z
  have he : (D.window j).symm (D.window j z) ∈ (D.window i).source := by
    rwa [(D.window j).left_inv (D.mem z)]
  have hh : (D.patch j).atlas.RegularAt (D.patch i).atlas
      (D.window i ∘ (D.window j).symm) (D.window j z) :=
    (D.compat j i _ ((D.window j).map_source (D.mem z)) he).2
  unfold RegularAt at hh
  rw [Function.comp_apply,(D.window j).left_inv (D.mem z)] at hh
  exact ⟨(D.window i).continuousAt hz,hh.2⟩

theorem backward {i : ι} {y : (D.patch i).model} (hy : y ∈ (D.window i).target) :
    (D.patch i).atlas.RegularAt D.atlas (D.window i).symm y := by
  let z := (D.window i).symm y
  let j := D.choice z
  have hh : (D.patch i).atlas.RegularAt (D.patch j).atlas
      (D.window j ∘ (D.window i).symm) y :=
    (D.compat i j _ hy (D.mem z)).2
  exact ⟨(D.window i).symm.continuousAt hy,hh.2⟩

end Cover

end Patching

end ANNS.ChapterIII.ComplexGeometry
