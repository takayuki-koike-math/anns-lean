module

public import ANNS.ChapterIII.PatchingAtlas

/-! # ANNS III.2.15. Testing maps on an open piece of the glued manifold. -/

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

variable {i : ι} {z : D.space} {A : Atlas X} {x : X}

theorem from_patch {f : D.space → X} (hz : z ∈ (D.window i).source) :
    D.atlas.RegularAt A f z ↔ (D.patch i).atlas.RegularAt A
      (f ∘ (D.window i).symm) (D.window i z) := by
  constructor
  · intro h
    have k := D.backward (i := i) ((D.window i).map_source hz)
    have he : D.atlas.RegularAt A f ((D.window i).symm (D.window i z)) := by
      rwa [(D.window i).left_inv hz]
    exact he.comp k
  · intro h
    apply (h.comp (D.forward hz)).congr
    exact ((D.window i).open_source.eventually_mem hz).mono fun y hy ↦
      congrArg f ((D.window i).left_inv hy)

theorem into_patch {f : X → D.space} (hz : f x ∈ (D.window i).source)
    (hv : ∀ᶠ u in 𝓝 x, f u ∈ (D.window i).source) :
    A.RegularAt D.atlas f x ↔ A.RegularAt (D.patch i).atlas (D.window i ∘ f) x := by
  refine ⟨fun h ↦ (D.forward hz).comp h,fun h ↦ ?_⟩
  exact ((D.backward (i := i) ((D.window i).map_source hz)).comp
    (F := D.window i ∘ f) h).congr (hv.mono fun _ hu ↦ (D.window i).left_inv hu)

theorem from_patch_of_eq {f : D.space → X} {g : (D.patch i).model → X}
    (hz : z ∈ (D.window i).source) (he : ∀ v ∈ (D.window i).source, g (D.window i v) = f v)
    (hg : (D.patch i).atlas.RegularAt A g (D.window i z)) :
    D.atlas.RegularAt A f z :=
  (hg.comp (D.forward hz)).congr (((D.window i).open_source.eventually_mem hz).mono he)

theorem covered (z : D.space) : ∃ i, z ∈ (D.window i).source := D.cover z

theorem countable [Countable ι] (h : ∀ i, SecondCountableTopology (D.patch i).model) :
    SecondCountableTopology D.space := by
  have : ∀ i, SecondCountableTopology (D.window i).source := fun i ↦ by
    let := h i
    exact (D.window i).toHomeomorphSourceTarget.secondCountableTopology
  apply secondCountableTopology_of_countable_cover
    (U := fun i ↦ (D.window i).source) (fun i ↦ (D.window i).open_source)
  exact eq_univ_of_forall fun z ↦ mem_iUnion.mpr (D.covered z)

theorem separated [T2Space X] {f : D.space → X} (hf : Continuous f)
    (hs : ∀ z w, f z = f w → ∃ i, T2Space (D.patch i).model ∧
      z ∈ (D.window i).source ∧ w ∈ (D.window i).source) : T2Space D.space := by
  constructor
  intro z w h
  by_cases he : f z = f w
  · obtain ⟨i,hi,hz,hw⟩ := hs z w he
    let e := D.window i
    obtain ⟨u,v,hu,hv,hu',hv',hd⟩ := t2_separation (fun k ↦ h (e.injOn hz hw k))
    exact ⟨_,_,e.isOpen_inter_preimage hu,e.isOpen_inter_preimage hv,
      ⟨hz,hu'⟩,⟨hw,hv'⟩,(hd.preimage e).mono inter_subset_right inter_subset_right⟩
  obtain ⟨u,v,hu,hv,hu',hv',hd⟩ := t2_separation he
  exact ⟨_,_,hu.preimage hf,hv.preimage hf,hu',hv',hd.preimage _⟩

end Cover

end Patching

end ANNS.ChapterIII.ComplexGeometry
