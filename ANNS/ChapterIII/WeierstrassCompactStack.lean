module

public import ANNS.ChapterIII.WeierstrassStack

/-! # Stacking over an entire compact part of the base

The stack can extend arbitrarily far in the vertical direction.
Compactness is needed only for the projected set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical
open Set Topology ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E X ι : Type} [TopologicalSpace E] [TopologicalSpace X]

theorem core_around (T : Triangulation X ι) {B : Set X} (hb : IsCompact B) :
    ∃ s : Finset ι, B ⊆ interior (core T s) := by
  choose u hu using core_near T
  obtain ⟨D,hD⟩ := hb.elim_finite_subcover (fun x => interior (core T (u x)))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hu x)⟩)
  refine ⟨D.biUnion u,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hD hx)
  refine interior_mono (s := core T (u y)) ?_ he
  intro z hz i hi
  exact hz i fun h => hi (Finset.mem_biUnion.mpr ⟨y,hy,h⟩)

variable {V : Set E} {n : ℕ} [T2Space E]

theorem stack_around (hv : IsOpen V) (T : Triangulation V ι) {g : Fin n → V → ℝ}
    (hg : ∀ i, Continuous (g i)) (mg : ∀ x, Monotone (fun i => g i x))
    (he : ∀ i j, OnFaces T {x | g i x = g j x})
    {K : Set E} (hk : IsCompact K) (hKV : K ⊆ V) {W : Set ℝ} (hw : IsOpen W) :
    ∃ A : Set E, IsOpen A ∧ K ⊆ A ∧ ∃ h : A ⊆ V,
      ∃ κ : Type, ∃ R : Triangulation (A ×ˢ W) κ,
        ∀ {p q}, Shared R p q →
          let u : V := ⟨p.val.1,h p.property.1⟩
          let v : V := ⟨q.val.1,h q.property.1⟩
          Shared T u v ∧ ∀ i, p.val.2 = g i u → q.val.2 = g i v := by
  obtain ⟨U,G,hu,hG,heq⟩ := interpolate T mg he
  let _ := isCompact_iff_compactSpace.mp hk
  obtain ⟨s,hs⟩ := core_around U (isCompact_range (IsEmbedding.inclusion hKV).continuous)
  obtain ⟨κ,P,hp⟩ := core_stack U s hg mg G hG heq
  let A := (Subtype.val : V → E) '' interior (core U s)
  have ha : IsOpen A := hv.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hx : K ⊆ A := fun x h => ⟨_,hs ⟨⟨x,h⟩,rfl⟩,rfl⟩
  have h : A ⊆ V := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have hc (p : A) : (⟨p.val,h p.property⟩ : V) ∈ core U s := by
    obtain ⟨z,hz,he'⟩ := p.property
    rw [show (⟨p.val,h p.property⟩ : V) = z from Subtype.ext he'.symm]
    exact interior_subset hz
  let j (p : A) : core U s := ⟨⟨p.val,h p.property⟩,hc p⟩
  let e (y : core U s) := y.val.val
  have he' : IsEmbedding e := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hj : IsOpenEmbedding j := open_factor he' ha.isOpenEmbedding_subtypeVal
  let l := Prod.map j (Subtype.val : W → ℝ) ∘ (Homeomorph.Set.prod A W)
  have hl : IsOpenEmbedding l :=
    (hj.prodMap hw.isOpenEmbedding_subtypeVal).comp (Homeomorph.Set.prod A W).isOpenEmbedding
  obtain ⟨τ,R,hr⟩ := restrict_open hl P
  refine ⟨A,ha,hx,h,τ,R,?_⟩
  intro p q hpq
  obtain ⟨h1,h2⟩ := hp (hr hpq)
  exact ⟨hu h1,h2⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
