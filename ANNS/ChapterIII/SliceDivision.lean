module

public import ANNS.ChapterIII.NormalExpansion
public import ANNS.ChapterIII.SliceAnalytic

/-! # ANNS Mini-Exercise III.2.8(i). One neighbourhood for all coefficients in adapted coordinates -/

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

open Atlas
namespace Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace Frame

variable (a : Frame A p m r) (b : Frame A q n s) {v : H m} {u : S}

open Coherence

theorem divide {x : X} {f : X → ℂ} (hx : x ∈ a.domain) (hf : A.Good f x)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) :
    ∃ c : Fin r → X → ℂ, ∀ᶠ y in 𝓝 x, (∀ j, A.Good (c j) y) ∧
      f y = ∑ j, c j y * last m r (a.e y) j := by
  have hg : AnalyticAt ℂ (f ∘ a.e.symm) (a.e x) := (good_iff a.admitted hx).mp hf
  have hv : ∀ᶠ z in 𝓝 (a.e x), last m r z = 0 → (f ∘ a.e.symm) z = 0 := by
    filter_upwards [(a.e.tendsto_symm hx).eventually hs,
      a.e.open_target.eventually_mem (a.e.map_source hx)] with z hz ht hn
    exact hz ((a.locus _ (a.e.map_target ht)).mpr (by rwa [a.e.right_inv ht]))
  obtain ⟨g,ha,he⟩ := normal_expansion hg hv
  refine ⟨fun j ↦ g j ∘ a.e,?_⟩
  have ht := a.e.continuousAt hx
  filter_upwards [a.e.open_source.eventually_mem hx,ht.eventually he,
    ht.eventually (eventually_all.mpr fun j ↦ (ha j).eventually_analyticAt)] with y hy hy' hd
  refine ⟨fun j ↦ (good_chart a.admitted hy).postcomp (hd j),?_⟩
  simpa only [Function.comp_apply,a.e.left_inv hy] using hy'

theorem expand {W : Opens X} (w : W ≤ a.domain) (t : Sec (A.vanish S) W)
    {x : X} (hx : x ∈ W) :
    ∃ (T : Opens X) (j : T ≤ W), x ∈ T ∧ ∃ c : Fin r → A.Ring T,
      ∀ y : T, (t.val : A.Ring W).val ⟨y.val,j y.property⟩ =
        ∑ i, (c i).val y * last m r (a.e y.val) i := by
  let s : A.Ring W := t.val
  have hv : ∀ᶠ y in 𝓝 x, y ∈ S → extend s y = 0 := by
    filter_upwards [W.isOpen.eventually_mem hx] with y hy hS
    exact (extend_eq s ⟨y,hy⟩).trans (t.property _ hS)
  obtain ⟨g,hg⟩ := a.divide (w hx) (extend_good s hx) hv
  obtain ⟨D,hd,ho,hxD⟩ := mem_nhds_iff.mp ((W.isOpen.eventually_mem hx).and hg)
  let T : Opens X := ⟨D,ho⟩
  let j : T ≤ W := fun _ hy ↦ (hd hy).1
  let c (i : Fin r) := A.ofGood T (g i) (fun _ hy ↦ (hd hy).2.1 i)
  refine ⟨T,j,hxD,c,fun y ↦ ?_⟩
  exact (extend_eq s ⟨y.val,j y.property⟩).symm.trans (hd y.property).2.2

end Frame

end Slice

end ANNS.ChapterIII.ComplexGeometry
