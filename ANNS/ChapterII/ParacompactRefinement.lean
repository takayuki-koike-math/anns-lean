module

public import ANNS.ChapterII.CechLifting
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Paracompact

/-! # ANNS II.3.79(iii). Simultaneous refinement of neighborhoods of tuples -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}

/-- Given one open neighborhood of each point in each ordered intersection, there
is a refinement whose nonempty ordered intersections lie in the neighborhoods
selected at their first vertex. The first vertex need only belong to the original
intersection. This also works for repeated indices. -/
theorem simultaneous_refinement [T2Space X] [ParacompactSpace X]
    (hu : iSup U = ⊤)
    (D : ∀ (t : Fin (n+1) → ι) (x : X), x ∈ meet U t → Opens X)
    (hD : ∀ t x hx, x ∈ D t x hx) :
    ∃ (V : X → Opens X) (_ : iSup V = ⊤) (r : Refinement U V), ∀ (t : Fin (n+1) → X),
      (meet V t : Set X).Nonempty → ∃ hx : t 0 ∈ meet U (r.index ∘ t),
        meet V t ≤ D (r.index ∘ t) (t 0) hx := by
  classical
  have hc : ⋃ i, (U i : Set X) = Set.univ := Set.iUnion_eq_univ_iff.mpr fun x ↦
    Opens.mem_iSup.mp (show x ∈ iSup U from hu.ge (show x ∈ (⊤ : Opens X) from trivial))
  obtain ⟨W,ho,hw,hf,hwu⟩ := precise_refinement (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) hc
  obtain ⟨B,hb,hbo,hbw⟩ := exists_iUnion_eq_closure_subset ho hf.point_finite hw
  have hbf : LocallyFinite (fun i ↦ closure (B i)) := hf.subset hbw
  choose sel hsel using Set.iUnion_eq_univ_iff.mp hb
  let J (x : X) := {i | x ∈ closure (B i)}
  have hfin (x : X) : (J x).Finite := hbf.point_finite x
  have aux (x : X) : ∃ V : Opens X, x ∈ V ∧ (V : Set X) ⊆ B (sel x) ∧
      (∀ (y : X), y ∈ V → ∀ i, y ∈ B i → i ∈ J x) ∧
      ∀ (t : Fin (n+1) → ι), (∀ k, t k ∈ J x) → ∃ hx : x ∈ meet U t, V ≤ D t x hx := by
    let := (hfin x).fintype
    obtain ⟨N,hN,hNo,hxN⟩ := mem_nhds_iff.mp (hbf.eventually_subset (fun _ ↦ isClosed_closure) x)
    let idx (t : Fin (n+1) → J x) : Fin (n+1) → ι := fun k ↦ (t k).val
    have good (t : Fin (n+1) → J x) : x ∈ meet U (idx t) := fun k ↦ hwu _ (hbw _ (t k).property)
    let L (t : Fin (n+1) → J x) := D (idx t) x (good t)
    let M := ⋂ t, (L t : Set X)
    have hMo : IsOpen M := isOpen_iInter_of_finite fun t ↦ (L t).isOpen
    have hM : x ∈ M := Set.mem_iInter.mpr fun t ↦ hD _ _ _
    refine ⟨⟨B (sel x) ∩ N ∩ M, ((hbo _).inter hNo).inter hMo⟩, ⟨⟨hsel x,hxN⟩,hM⟩,
      fun _ hy ↦ hy.1.1,?_,?_⟩
    · exact fun y hy i hi ↦ hN hy.1.2 (show y ∈ closure (B i) from subset_closure hi)
    · intro t ht
      let jt : Fin (n+1) → J x := fun k ↦ ⟨t k,ht k⟩
      exact ⟨good jt,fun _ hy ↦ Set.mem_iInter.mp hy.2 jt⟩
  choose V hv hvb htouch hsim using aux
  have cv : iSup V = ⊤ := top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hv x⟩)
  let r : Refinement U V := ⟨sel,fun x y hy ↦ hwu _ (hbw _ (subset_closure (hvb x hy)))⟩
  refine ⟨V,cv,r,?_⟩
  rintro t ⟨y,hy⟩
  obtain ⟨hx,hd⟩ := hsim (t 0) (r.index ∘ t) (fun k ↦ htouch (t 0) y (hy 0) _ (hvb (t k) (hy k)))
  exact ⟨hx,fun _ hz ↦ hd (hz 0)⟩

end ANNS.ChapterII.OrderedCech.Comparison
