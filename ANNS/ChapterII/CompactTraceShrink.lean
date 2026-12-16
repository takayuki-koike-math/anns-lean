module

public import ANNS.ChapterII.CompactSeparation

/-! # ANNS II.3.115. Extending a relative open and shrinking all intersections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable {Z : Set X}

theorem extend {U : Opens (TopCat.of Z)} {B : Opens X} (h : U ≤ tr Z B) :
    ∃ P : Opens X, P ≤ B ∧ tr Z P = U := by
  obtain ⟨D,hD,e⟩ := (isOpen_induced_iff (f := (Subtype.val : Z → X))).mp U.isOpen
  let W : Opens X := ⟨D,hD⟩
  have hw : tr Z W = U := SetLike.coe_injective e
  refine ⟨W ⊓ B,inf_le_right,?_⟩
  change tr Z W ⊓ tr Z B = U
  rw [hw,inf_eq_left.mpr h]

/-- II.3.114 when only an upper bound on the trace of each intersection
is specified. No containment of the given neighborhoods in the old
intersections is required. -/
theorem shrink [Trace.PointSeparated Z] [Finite ι] (hZ : IsCompact Z)
    (P : ι → Opens X) (hP : Z ⊆ (iSup P : Opens X))
    (D : (Fin (n+1) → ι) → Opens X)
    (hD : ∀ t, meet (tr Z ∘ P) t ≤ tr Z (D t)) :
    ∃ V : ι → Opens X, Z ⊆ (iSup V : Opens X) ∧ (∀ j, V j ≤ P j) ∧
      ∀ t, meet V t ≤ D t := by
  let Q := fun t ↦ meet P t ⊓ D t
  have hc : Z ⊆ ⋃ j, (P j : Set X) := fun x hx ↦
    Set.mem_iUnion.mpr (Opens.mem_iSup.mp (hP hx))
  have ht (t : Fin (n+1) → ι) :
      (Q t : Set X) ∩ Z = (⋂ k, (P (t k) : Set X)) ∩ Z := by
    ext x
    constructor
    · exact fun h ↦ ⟨Set.mem_iInter.mpr h.1.1,h.2⟩
    · rintro ⟨hx,hz⟩
      have hm : (⟨x,hz⟩ : Z) ∈ meet (tr Z ∘ P) t := fun k ↦ Set.mem_iInter.mp hx k
      exact ⟨⟨Set.mem_iInter.mp hx,hD t hm⟩,hz⟩
  obtain ⟨V,hV,hc',hl,hd⟩ := shrink_intersections hZ n (fun j ↦ (P j : Set X))
    (fun j ↦ (P j).isOpen) hc (fun t ↦ (Q t : Set X)) (fun t ↦ (Q t).isOpen) ht
  exact ⟨fun j ↦ ⟨V j,hV j⟩,
    fun _ hx ↦ Opens.mem_iSup.mpr (Set.mem_iUnion.mp (hc' hx)),
    fun j _ hx ↦ hl j hx,fun t _ hx ↦ (hd t (Set.mem_iInter.mpr hx)).2⟩

end ANNS.ChapterII.OrderedCech.Comparison.Trace
