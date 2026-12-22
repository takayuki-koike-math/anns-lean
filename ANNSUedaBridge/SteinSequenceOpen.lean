module

public import ANNS.ChapterIII.KazamaBarrier
public import ANNS.ChapterIII.ContractionHull
public import ANNS.ChapterIII.ComplexLineAtlas

/-! # ANNS IV.2.13. The Stein condition for any open set in the complex line -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.SteinSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry AnalyticGeometry Atlas

open ANNS.ChapterIII.Kazama.Suspension (bounded_coordinate hull_isClosed globalize)

abbrev plane (V : Opens ℂ) : LocRingSpC := line.object.restrict V

theorem complex (V : Opens ℂ) : IsComplexSpace (plane V) :=
  Contraction.open_complex (example_2_31_i line.manifold) V

theorem realize (V : Opens ℂ) (f : ℂ → ℂ) (h : AnalyticOnNhd ℂ f (V : Set ℂ)) :
    ∃ s : Ringed.Sections (plane V).space ⊤, ∀ z : V,
      (plane V).value (U:=⊤) ⟨z,trivial⟩ s = f z := by
  let t := ofGood line V f (fun x hx => line_good.mpr (h x hx))
  obtain ⟨s,v⟩ := globalize (R:=line.object) (W:=V) t
  exact ⟨s,fun z => (v z).trans (Atlas.value t z)⟩

theorem separates (V : Opens ℂ) : SeparatesPoints (plane V) := by
  intro x y ne
  obtain ⟨s,e⟩ := realize V id (fun _ _ => analyticAt_id)
  exact ⟨s,fun h => ne (Subtype.ext ((e x).symm.trans (h.trans (e y))))⟩

theorem bound (V : Opens ℂ) (K : Set V) (f : ℂ → ℂ)
    (h : AnalyticOnNhd ℂ f (V : Set ℂ)) (r : ℝ)
    (b : ∀ x ∈ K, ‖f x‖ ≤ r) :
    ∀ x : V, x ∈ HolomorphicHull (plane V) K → ‖f x‖ ≤ r := by
  obtain ⟨s,e⟩ := realize V f h
  intro x v
  rw [← e x]
  exact v s r (fun z hz => by rw [e z];exact b z hz)

theorem stein (V : Opens ℂ) : SteinSpace (plane V) := by
  refine ⟨?_,separates V⟩
  intro K k
  let S : Set V := HolomorphicHull (plane V) K
  let L : Set ℂ := closure (Subtype.val '' S)
  have t : IsCompact L ∧ L ⊆ V := by
    refine bounded_coordinate (S:=S) Subtype.val continuous_subtypeVal (fun x => x.property)
      k (bound V K id (fun _ _ => analyticAt_id)) ?_
    intro z hz
    exact bound V K (fun x => (x-z)⁻¹) (fun x hx =>
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr fun e => hz ((show x = z from e) ▸ hx)))
  let j : L → V := fun z => ⟨z.val,t.2 z.property⟩
  have c : Continuous j := continuous_subtypeVal.subtype_mk _
  let _ := isCompact_iff_compactSpace.mp t.1
  refine (isCompact_range c).of_isClosed_subset (hull_isClosed (complex V) K) ?_
  intro x hx
  exact ⟨⟨x.val,subset_closure ⟨x,hx,rfl⟩⟩,rfl⟩

end
end ANNS.ChapterIV.SteinSequence
