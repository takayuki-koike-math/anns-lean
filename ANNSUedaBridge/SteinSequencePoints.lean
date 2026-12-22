module

public import ANNSUedaBridge.SteinSequenceOpen
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # ANNS IV.2.13. The compact sequence, its isolated points and a basis of Stein opens -/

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

/-- Index zero denotes the point 1, with limit point 0 kept separate. -/
def point (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1)
def K : Set ℂ := insert 0 (Set.range point)

theorem point_ne (n : ℕ) : point n ≠ 0 := by
  have h : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact div_ne_zero one_ne_zero h

theorem point_injective : Injective point := by
  intro i j e
  simp only [point,one_div,inv_inj,add_left_inj] at e
  exact Nat.cast_injective (R:=ℂ) e

theorem point_limit : Tendsto point atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem compact : IsCompact K := point_limit.isCompact_insert_range

theorem compact_delete (n : ℕ) : IsCompact (K \ {point n}) := by
  let f (i : ℕ) := if i = n then (0 : ℂ) else point i
  have e : Tendsto f atTop (𝓝 0) := point_limit.congr' (by
    filter_upwards [eventually_gt_atTop n] with i hi
    exact (ite_eq_right hi.ne').symm)
  have q : K \ {point n} = insert 0 (Set.range f) := by
    ext z
    constructor
    · rintro ⟨a,b⟩
      rcases a with h|⟨i,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,ite_eq_right (fun h => b (congrArg point h))⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨Or.inl rfl,(point_ne n).symm⟩
      by_cases t : i = n
      · rw [show f i = 0 from ite_eq_left t]
        exact ⟨Or.inl rfl,(point_ne n).symm⟩
      rw [show f i = point i from ite_eq_right t]
      exact ⟨Or.inr ⟨i,rfl⟩,fun h => t (point_injective h)⟩
  rw [q]
  exact e.isCompact_insert_range

def pt (n : ℕ) : K := ⟨point n,Or.inr ⟨n,rfl⟩⟩

theorem pt_injective : Injective pt :=
  fun _ _ h => point_injective (congrArg Subtype.val h)

theorem isolated (n : ℕ) : IsClopen ({pt n} : Set K) := by
  refine ⟨isClosed_singleton,?_⟩
  have h : ({pt n} : Set K) = Subtype.val ⁻¹' (K \ {point n})ᶜ := by
    ext x
    change x = pt n ↔ ¬ (x.val ∈ K ∧ x.val ≠ point n)
    exact ⟨fun e b => b.2 (congrArg Subtype.val e),
      fun k => Subtype.ext (Classical.byContradiction fun b => k ⟨x.property,b⟩)⟩
  rw [h]
  exact (compact_delete n).isClosed.isOpen_compl.preimage continuous_subtypeVal

theorem basis (U : Set ℂ) (h : IsOpen U) (i : K ⊆ U) :
    ∃ V : Opens ℂ, K ⊆ V ∧ (V : Set ℂ) ⊆ U ∧ IsComplexSpace (plane V) ∧ SteinSpace (plane V) :=
  ⟨⟨U,h⟩,i,Subset.rfl,complex _,stein _⟩

end
end ANNS.ChapterIV.SteinSequence
