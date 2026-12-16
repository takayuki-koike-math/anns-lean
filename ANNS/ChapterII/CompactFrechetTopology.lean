module

public import ANNS.ChapterII.CompactFrechet

/-! # II.3.118. Products, cycles and the Čech quotient topology

The quotient is locally convex even before assuming that it is Hausdorff.
Completeness for the compatible additive uniformity is explicitly included.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


structure Frechet (E : Type*) [AddCommGroup E] [Module ℂ E] [UniformSpace E] : Prop where
  uniform : IsUniformAddGroup E
  hausdorff : T2Space E
  complete : CompleteSpace E
  countable : FirstCountableTopology E
  seminorms : PolynormableSpace ℂ E

variable (F : AbSheaf X) [SectionSpaces F] (U : ι → Opens X)

def FrechetIntersections : Prop :=
  ∀ n (t : Fin (n+1) → ι), Frechet (S F.obj (meet U t))

theorem cochains [Finite ι] (h : FrechetIntersections F U) (n : ℕ) :
    Frechet (A F U n) := by
  have : ∀ t : Fin (n+1) → ι, T2Space (S F.obj (meet U t)) := fun t ↦ (h n t).hausdorff
  have : ∀ t : Fin (n+1) → ι, CompleteSpace (S F.obj (meet U t)) := fun t ↦ (h n t).complete
  have : ∀ t : Fin (n+1) → ι, FirstCountableTopology (S F.obj (meet U t)) :=
    fun t ↦ (h n t).countable
  have : ∀ t : Fin (n+1) → ι, PolynormableSpace ℂ (S F.obj (meet U t)) :=
    fun t ↦ (h n t).seminorms
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  exact (withSeminorms_pi (fun t : Fin (n+1) → ι ↦
    PolynormableSpace.withSeminorms ℂ (S F.obj (meet U t)))).toPolynormableSpace

theorem closed_cycles [Finite ι] (h : FrechetIntersections F U) (n : ℕ) :
    IsClosed (Zc F U n : Set (A F U n)) := by
  have := (cochains F U h (n+1)).hausdorff
  exact (diff F U n).isClosed_ker

theorem cycle_spaces [Finite ι] (h : FrechetIntersections F U) (n : ℕ) :
    Frechet (Zc F U n) := by
  obtain ⟨hg,ht,hc,hf,hp⟩ := cochains F U h n
  exact ⟨(Zc F U n).toAddSubgroup.isUniformAddGroup,inferInstance,
    (closed_cycles F U h n).completeSpace_coe,
    Topology.IsInducing.firstCountableTopology (f := (Zc F U n).subtype) .subtypeVal,inferInstance⟩

theorem quotient_locally_convex [Finite ι] (h : FrechetIntersections F U) (n : ℕ) :
    PolynormableSpace ℂ (Q F U n) ∧ FirstCountableTopology (Q F U n) := by
  obtain ⟨hg,_,_,hf,hp⟩ := cycle_spaces F U h n
  exact ⟨(ANNS.Frechet.quotient_withSeminorms (PolynormableSpace.withSeminorms ℂ
    (Zc F U n)) (Bc F U n)).toPolynormableSpace,
    QuotientAddGroup.instFirstCountableTopology (Bc F U n).toAddSubgroup⟩

theorem hausdorff_iff (n : ℕ) :
    T2Space (Q F U n) ↔ IsClosed (Bc F U n : Set (Zc F U n)) := by
  constructor
  · intro ht
    have e : (Bc F U n : Set (Zc F U n)) = (Bc F U n).mkQL ⁻¹' {0} := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).symm
    rw [e]
    exact isClosed_singleton.preimage (Bc F U n).mkQL.continuous
  · intro hc
    exact inferInstance

theorem quotient_frechet [Finite ι] (h : FrechetIntersections F U) (n : ℕ)
    (ht : T2Space (Q F U n)) :
    letI := ANNS.Frechet.quotientUniformity (Bc F U n)
    Frechet (Q F U n) := by
  obtain ⟨hg,_,hc,hf,_⟩ := cycle_spaces F U h n
  obtain ⟨hp,hq⟩ := quotient_locally_convex F U h n
  let := ANNS.Frechet.quotientUniformity (Bc F U n)
  exact ⟨isUniformAddGroup_of_addCommGroup,ht,
    QuotientAddGroup.completeSpace_right _ (Bc F U n).toAddSubgroup,hq,hp⟩

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
