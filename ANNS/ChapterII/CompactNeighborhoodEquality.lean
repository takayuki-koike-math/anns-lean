module

public import ANNS.ChapterII.CompactNeighborhood

/-! # ANNS II.3.112. Eventual equality on a common smaller open -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Along

variable {F : AbSheaf X} {Z : Set X}

variable {U V : Opens X} {G : AbSheaf X} {n : ℕ}
open Trace

theorem res_trans {W : Opens X} (p : U ≤ V) (i : W ≤ U) (x : ambient F V n) :
    restriction i (restriction p x) = restriction (i.trans p) x := by
  unfold restriction change
  rw [Ext.mk₀_comp_mk₀_assoc,← Functor.map_comp,← Functor.map_comp]
  rfl

/-- Test equality of the germs of two classes given on possibly different opens. -/
theorem theta_eq_iff [Trace.PointSeparated Z] (hZ : IsCompact Z)
    (hu : Z ⊆ (U : Set X)) (hv : Z ⊆ (V : Set X)) (x : ambient F U n) (y : ambient F V n) :
    theta hu F n x = theta hv F n y ↔
      ∃ (W : Opens X) (_ : Z ⊆ (W : Set X)) (i : W ≤ U) (j : W ≤ V),
        restriction i x = restriction j y := by
  constructor
  · intro e
    have h : Z ⊆ ((U ⊓ V : Opens X) : Set X) := Set.subset_inter hu hv
    have hz : theta h F n (restriction inf_le_left x - restriction inf_le_right y) = 0 := by
      rw [map_sub,theta_res h hu,theta_res h hv,sub_eq_zero]
      exact e
    obtain ⟨W,hw,k,hk⟩ := detects hZ F n _ h _ hz
    rw [res_sub,res_trans,res_trans,sub_eq_zero] at hk
    exact ⟨W,hw,k.trans inf_le_left,k.trans inf_le_right,hk⟩
  · rintro ⟨W,hw,i,j,e⟩
    rw [← theta_res hw hu i,← theta_res hw hv j,e]

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
