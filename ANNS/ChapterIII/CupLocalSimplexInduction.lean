module

public import ANNS.ChapterIII.CupLocalSimplexBasis

/-! # Induction on a compact local basis closed under intersections -/

@[expose] public section
noncomputable section

open CategoryTheory Set
open scoped Classical

namespace ANNS.ChapterIII.IntersectionCup

variable {M : TopCat.{0}} {F : Set (Set M)} {W : Set M}

namespace LocalSimplexBasis

/-- Induct on the index set, allowing the family to vary. The intersection
with the next member is a union indexed by the same smaller index set. -/
theorem finite_union_induction
    (hi : ∀ K ∈ F, ∀ L ∈ F, K ∩ L ∈ F)
    (hc : ∀ K ∈ F, IsCompact K)
    (P : Set M → Prop) (he : P ∅) (hf : ∀ K ∈ F, P K)
    (hs : ∀ K L, IsCompact K → IsCompact L → P K → P L → P (K ∩ L) → P (K ∪ L))
    {ι : Type} (s : Finset ι) :
    ∀ f : ι → Set M, (∀ i ∈ s, f i ∈ F) →
      IsCompact (⋃ i ∈ s,f i) ∧ P (⋃ i ∈ s,f i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro f _
    rw [show (⋃ i ∈ (∅ : Finset ι),f i) = ∅ by simp]
    exact ⟨isCompact_empty,he⟩
  | @insert i s _ ih =>
    intro f h
    have hx := h i (Finset.mem_insert_self _ _)
    have hy (j : ι) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    obtain ⟨hK,hP⟩ := ih f hy
    have hI := (ih (fun j => f i ∩ f j) (fun j hj => hi _ hx _ (hy j hj))).2
    have heq : f i ∩ (⋃ j ∈ s,f j) = ⋃ j ∈ s,f i ∩ f j := by
      ext y
      constructor
      · rintro ⟨hu,hv⟩
        obtain ⟨j,hj,hw⟩ := mem_iUnion₂.mp hv
        exact mem_iUnion₂.mpr ⟨j,hj,hu,hw⟩
      · intro h'
        obtain ⟨j,hj,hu,hv⟩ := mem_iUnion₂.mp h'
        exact ⟨hu,mem_iUnion₂.mpr ⟨j,hj,hv⟩⟩
    rw [Finset.set_biUnion_insert]
    exact ⟨(hc _ hx).union hK,hs _ _ (hc _ hx) hK (hf _ hx) hP (heq.symm ▸ hI)⟩

end LocalSimplexBasis

/-- The compact enlargement can be taken closed with the given compactum
in its interior. -/
theorem basis_induction_closed [T2Space M]
    (hb : ∀ y ∈ W, ∀ U : Set M, IsOpen U → y ∈ U → ∃ K ∈ F, y ∈ interior K ∧ K ⊆ U)
    (hi : ∀ K ∈ F, ∀ L ∈ F, K ∩ L ∈ F)
    (hc : ∀ K ∈ F, IsCompact K)
    (P : Set M → Prop) (he : P ∅) (hf : ∀ K ∈ F, P K)
    (hs : ∀ K L, IsCompact K → IsCompact L → P K → P L → P (K ∩ L) → P (K ∪ L))
    {K U : Set M} (hk : IsCompact K) (hw : K ⊆ W) (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ L, IsCompact L ∧ IsClosed L ∧ K ⊆ interior L ∧ L ⊆ U ∧ P L := by
  obtain ⟨s,hf',hk',hu'⟩ := LocalSimplexBasis.finite_cover hb hk hw hu hku
  obtain ⟨hl,hp⟩ := LocalSimplexBasis.finite_union_induction hi hc P he hf hs s
    (fun L => L) hf'
  refine ⟨_,hl,hl.isClosed,hk'.trans ?_,hu',hp⟩
  intro x hx
  obtain ⟨i,hi',hx'⟩ := mem_iUnion₂.mp hx
  exact interior_mono (show i ⊆ ⋃ j ∈ s,j from fun y hy => mem_iUnion₂.mpr ⟨i,hi',hy⟩) hx'

theorem basis_induction [T2Space M]
    (hb : ∀ y ∈ W, ∀ U : Set M, IsOpen U → y ∈ U → ∃ K ∈ F, y ∈ interior K ∧ K ⊆ U)
    (hi : ∀ K ∈ F, ∀ L ∈ F, K ∩ L ∈ F)
    (hc : ∀ K ∈ F, IsCompact K)
    (P : Set M → Prop) (he : P ∅) (hf : ∀ K ∈ F, P K)
    (hs : ∀ K L, IsCompact K → IsCompact L → P K → P L → P (K ∩ L) → P (K ∪ L))
    {K U : Set M} (hk : IsCompact K) (hw : K ⊆ W) (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ L, IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧ P L := by
  obtain ⟨L,hL,_,hsub,hU,hP⟩ := basis_induction_closed hb hi hc P he hf hs hk hw hu hku
  exact ⟨L,hL,hsub.trans interior_subset,hU,hP⟩

end ANNS.ChapterIII.IntersectionCup
