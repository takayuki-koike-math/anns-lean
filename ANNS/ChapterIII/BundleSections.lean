module

public import ANNS.ChapterIII.AtlasLinearMaps
public import ANNS.ChapterIII.BundleCountability

/-! # ANNS III.2. Holomorphicity and local coefficients in a bundle atlas -/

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

open Bundle Atlas

namespace BundleAtlas

variable {ι : Type} {proj : Z → X} (A : Atlas X) (B : Atlas Y)
    (t : ι → Trivialization Y proj) (c : ∀ p, ∃ i, p ∈ (t i).baseSet)

variable (h : Holomorphic A B t) {W : Type} [TopologicalSpace W] {D : Atlas W}
  {f : W → Z} {x : W}

theorem regular_iff {i : ι} (near : ∀ᶠ z in 𝓝 x, f z ∈ (t i).source)
    (hx : f x ∈ (t i).source) :
    D.RegularAt (atlas A B t c h) f x ↔ D.RegularAt (A.prod B) (t i ∘ f) x := by
  constructor
  · exact fun hf ↦ (trivialization A B t c h i hx).comp hf
  intro hf
  let e := (t i).toOpenPartialHomeomorph
  apply ((trivialization_inv A B t c h i (e.map_source hx)).comp (F := t i ∘ f) hf).congr
  exact near.mono fun z hz ↦ e.left_inv hz

theorem in_frame {i : ι} (hx : proj (f x) ∈ (t i).baseSet)
    (hb : D.RegularAt A (proj ∘ f) x) :
    D.RegularAt (atlas A B t c h) f x ↔ D.RegularAt B (fun z ↦ (t i (f z)).2) x := by
  have hs : ∀ᶠ z in 𝓝 x, f z ∈ (t i).source :=
    (hb.1.eventually ((t i).open_baseSet.eventually_mem hx)).mono
      fun _ hz ↦ (t i).mem_source.mpr hz
  rw [regular_iff A B t c h hs ((t i).mem_source.mpr hx),prod_iff]
  have ht : D.RegularAt A (Prod.fst ∘ t i ∘ f) x :=
    hb.congr (hs.mono fun _ hz ↦ ((t i).proj_toFun _ hz).symm)
  exact and_iff_right ht

theorem section_iff {s : X → Z} (hs : ∀ p, proj (s p) = p) {i : ι} {p : X}
    (hp : p ∈ (t i).baseSet) :
    A.RegularAt (atlas A B t c h) s p ↔ A.RegularAt B (fun x ↦ (t i (s x)).2) p := by
  have hr : A.RegularAt A (proj ∘ s) p := (identity A p).congr
    (Eventually.of_forall fun y ↦ (hs y).symm)
  exact in_frame A B t c h (i := i) (by rw [hs]; exact hp) hr

end BundleAtlas

end ANNS.ChapterIII.ComplexGeometry
