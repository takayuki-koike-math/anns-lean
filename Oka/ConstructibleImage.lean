module

public import Oka.ConstructiblePiece

/-! A proper holomorphic image preserves finite Boolean descriptions by analytic subsets on compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}

theorem Formula.image_inter (w : Formula X S) (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) :
    OnCompacts Y (f.base '' (E ∩ S)) := by
  intro D c
  induction w with
  | @piece A B u v =>
    rw [show E ∩ (A \ B) = (E ∩ A) \ B by ext x; exact and_assoc.symm]
    have b := AnalyticSets.inter a u
    exact Constructible.piece b (proper_subset h b.closed inter_subset_left) v c
  | union _ _ l r =>
    rw [inter_union_distrib_left,Set.image_union]
    exact l.union r

theorem OnCompacts.image (w : OnCompacts X S) (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (i : S ⊆ E) :
    OnCompacts Y (f.base '' S) := by
  intro D c
  obtain ⟨A,t,r⟩ := w (compact_over h c)
  apply (t.image_inter a h c).congr
  intro y hy
  constructor
  · rintro ⟨x,⟨l,u⟩,rfl⟩
    exact ⟨x,(r x ⟨l,hy⟩).mpr u,rfl⟩
  rintro ⟨x,l,rfl⟩
  exact ⟨x,⟨i l,(r x ⟨i l,hy⟩).mp l⟩,rfl⟩

theorem proper_image (w : OnCompacts X S) (h : IsProperMap f.base) :
    OnCompacts Y (f.base '' S) :=
  w.image (analytic_univ _) (h.comp isClosed_univ.isClosedEmbedding_subtypeVal.isProperMap) (Set.subset_univ _)

theorem Formula.preimage (f : X ⟶ Y) (d : Formula Y D) : Formula X (f.base ⁻¹' D) := by
  induction d with
  | piece t l =>
    exact Formula.piece (analytic_preimage f.hol t) (analytic_preimage f.hol l)
  | union _ _ u v => exact u.union v

theorem OnCompacts.preimage (f : X ⟶ Y) (d : OnCompacts Y D) : OnCompacts X (f.base ⁻¹' D) := by
  intro K c
  obtain ⟨A,t,e⟩ := d (c.image f.base.hom.continuous)
  exact ⟨_,t.preimage f,fun x h => e _ (Set.mem_image_of_mem f.base h)⟩
end Oka.Grauert.AnalyticSpace.Constructible
