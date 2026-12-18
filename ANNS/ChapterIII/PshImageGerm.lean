module

public import ANNS.ChapterIII.PshOpenPresentation

/-! # ANNS III.2.88. Pushing an ambient extension germ through an open immersion into a reduced complex space. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

open ANNS.OneVariable Tangent Metric

open LocRingSpC Oka.Grauert

theorem open_push (h : IsComplexSpace R) (hr : Reduced R)
    (i : T ⟶ R) [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (p : T.space) {P : Condition E} {v : R.space → E}
    (hv : Extends (base ht) P (v ∘ i.val.base) p) :
    Extends (base h) P v (i.val.base p) := by
  apply (same_reduced h hr).iff_at.mpr
  obtain ⟨a,S,w,ho,hp,hw,he⟩ :=
    (same_reduced ht (ReducedFunctions.reduced_open i hr)).iff_at.mp hv
  let W := imageOpen i a.base
  let e := intoImage i a.base
  let j (x : R.space) : H a.dim := if hx : x ∈ W then a.j (e.symm ⟨x,hx⟩) else 0
  have ej (x : W) : j x = a.j (e.symm x) := dite_eq_left x.property
  have em (z : T.space) (hz : z ∈ a.base) : j (i.val.base z) = a.j z := by
    have hy := ej (e ⟨z,hz⟩)
    rw [e.symm_apply_apply] at hy
    exact hy
  have hW : i.val.base p ∈ W := ⟨p,a.mem,rfl⟩
  have hj : Presentation (onOpen (ReducedFunctions.functions h hr) W) (fun z : W ↦ j z) := by
    rw [funext ej]
    exact (reverse_chart (image_chart i a.base h hr ht)).presentation a.pres
  refine ⟨⟨W,hW,_,j,hj⟩,S,w,ho,?_,hw,?_⟩
  · change j (i.val.base p) ∈ S
    rwa [em p a.mem]
  change v =ᶠ[𝓝 (i.val.base p)] w ∘ j
  rw [← (show Topology.IsOpenEmbedding i.val.base from hi.base_open).map_nhds_eq p]
  apply eventually_map.mpr
  filter_upwards [he,a.base.isOpen.mem_nhds a.mem] with z hz hz'
  exact hz.trans (congrArg w (em z hz').symm)

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
