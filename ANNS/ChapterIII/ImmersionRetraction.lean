module

public import ANNS.ChapterIII.ChartDerivatives
public import Oka.LocalImmersion

/-! # ANNS III.2.9. Recovery from the image in a neighbourhood via Oka's local inverse lemma -/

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

namespace Chart

variable {a : Chart X} {b : Chart Y} {c : Chart Z} {x : X} {y : Y}
    {F : X → Y} {G : Y → Z}

/-- Realize a holomorphic coordinate germ between charts as an actual map germ. -/
theorem reassemble {g : H b.dim → H a.dim} (hb : y ∈ b.e.source)
    (ha : x ∈ a.e.source) (hg : AnalyticAt ℂ g (b.e y)) (he : g (b.e y) = a.e x) :
    RegularAt b a (a.e.symm ∘ g ∘ b.e) y := by
  have ht : g (b.e y) ∈ a.e.target := he.symm ▸ a.e.map_source ha
  refine ⟨((a.e.continuousAt_symm ht).comp hg.continuousAt).comp (b.e.continuousAt hb),hg.congr ?_⟩
  filter_upwards [b.e.open_target.eventually_mem (b.e.map_source hb),
    hg.continuousAt.eventually (a.e.open_target.eventually_mem ht)] with z hz hv
  simp only [coord,Function.comp_apply,b.e.right_inv hz,a.e.right_inv hv]

theorem coord_left (hf : RegularAt a b F x) (ha : x ∈ a.e.source)
    (hi : Function.Injective (a.deriv b F x)) :
    ∃ g : H b.dim → H a.dim, AnalyticAt ℂ g (b.e (F x)) ∧ g (b.e (F x)) = a.e x ∧
      g ∘ a.coord b F =ᶠ[𝓝 (a.e x)] id := by
  obtain ⟨g,hg,he⟩ := Oka.Stein.inverse_germ hf.2 hi
  have hp := he.self_of_nhds
  rw [coord_at ha] at hg hp
  exact ⟨g,hg,hp,he⟩

theorem local_left_inverse (hf : RegularAt a b F x) (ha : x ∈ a.e.source)
    (hb : F x ∈ b.e.source) (hi : Function.Injective (a.deriv b F x)) :
    ∃ G : Y → X, RegularAt b a G (F x) ∧ G ∘ F =ᶠ[𝓝 x] id := by
  obtain ⟨g,hg,h₀,he⟩ := coord_left hf ha hi
  refine ⟨_,reassemble hb ha hg h₀,?_⟩
  filter_upwards [(a.e.continuousAt ha).eventually he,a.e.open_source.eventually_mem ha]
    with z hz hs
  change a.e.symm (g (b.e (F z))) = z
  change g (a.coord b F (a.e z)) = a.e z at hz
  rw [coord_at hs] at hz
  rw [hz,a.e.left_inv hs]

end Chart

end ANNS.ChapterIII.ComplexGeometry
