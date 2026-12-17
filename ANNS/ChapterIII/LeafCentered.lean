module

public import ANNS.ChapterIII.IntegralLeaf
public import ANNS.ChapterIII.LeafAmbientChange

/-! # ANNS III.2.10. A pointwise criterion requiring only one ambient chart at each point -/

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

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L] {M : Set X}

/-- A pointwise test in the distinguished charts suffices. -/
theorem Integral.of_centered (h : A.Pure n) (hi : Continuous ι)
    (hc : ∀ p : L, HorizontalAt (hypersurface (h.coord (ι p)) M)
      (h.coord (ι p) ∘ ι ∘ (chartAt E p).symm) (chartAt E p p)) :
    Integral E A M ι n := by
  refine ⟨h,hi,?_⟩
  intro q b hb z hz
  let e := chartAt E q
  let p := e.symm z
  let d := chartAt E p
  let a := h.coord (ι p)
  let r := e.symm.trans d
  have hp : p ∈ d.source := mem_chart_source _ _
  have hz' : z ∈ r.source := ⟨hz.1,hp⟩
  have hf : HorizontalAt (hypersurface a M) (a ∘ ι ∘ d.symm) (r z) := hc p
  have ht := hf.reparam (r := r) (smooth_change q p hz') (real_change q p hz')
  have hu : ι p ∈ b.source := hz.2
  have hv : b (ι p) ∈ (b.symm.trans a).source :=
    ⟨b.map_source hu,by change b.symm (b (ι p)) ∈ a.source; rw [b.left_inv hu]; exact h.mem _⟩
  have hd : ContinuousAt e.symm z := e.continuousAt_symm hz.1
  have hj : ContinuousAt (ι ∘ e.symm) z := hi.continuousAt.comp hd
  have hk : ContinuousAt (b ∘ ι ∘ e.symm) z := (b.continuousAt hu).comp (f := ι ∘ e.symm) hj
  apply HorizontalAt.change (h.admitted (ι p)) hb hk hv
  apply ht.congr
  filter_upwards [hd.eventually (d.open_source.eventually_mem hp),
    hj.eventually (b.open_source.eventually_mem hu)] with w hw hy
  change a (ι (d.symm (d (e.symm w)))) = a (b.symm (b (ι (e.symm w))))
  change ι (e.symm w) ∈ b.source at hy
  rw [d.left_inv hw,b.left_inv hy]

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
