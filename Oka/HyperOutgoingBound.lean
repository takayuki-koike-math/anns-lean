module

public import Oka.HyperRankIdentity

/-! The rank of any differential leaving a fixed diagonal is bounded by the entire outgoing sum. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (F : D ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms]
variable {A B : D}
variable (E : E₂CohomologicalSpectralSequence D) (a n : ℤ) (l : Region E a)
open Pages

theorem sum_single (f : ℤ → ℕ) {x : ℤ} {s : Finset ℤ} (v : x ∈ s) :
    f x ≤ ∑ q ∈ s, f q :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) v

theorem rank_zero_iff [F.Faithful] {g : A ⟶ B} (v : FiniteAt F A) :
    rank F g = 0 ↔ g = 0 := by
  refine ⟨fun h => F.map_injective ?_,rank_of_zero F⟩
  rw [F.map_zero]
  apply ModuleCat.hom_ext
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)

include l

theorem page_le_total (r : ℤ) (hr : 2 ≤ r) : outRank F E a n r hr ≤ outgoingSum F E a n := by
  by_cases h : n-a+2 ≤ r
  · rw [out_zero _ _ _ _ _ _ l h]
    exact Nat.zero_le _
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, r = k+2 := ⟨(r-2).toNat,by omega⟩
  have g : k ∈ Finset.range (n-a).toNat := Finset.mem_range.mpr (by omega)
  let b := fun i : ℕ => outRank F E a n (i+2) (le_add_of_nonneg_left (Int.natCast_nonneg i))
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) g

theorem outgoing_le (q r : ℤ) (hr : 2 ≤ r) :
    rank F (outgoing E r hr (n-q) q) ≤ outgoingSum F E a n := by
  refine le_trans ?_ (page_le_total F E a n l r hr)
  by_cases v : rank F (outgoing E r hr (n-q) q) = 0
  · rw [v]
    exact Nat.zero_le _
  have m := domain_mem F E a r hr l _ _ v
  exact sum_single (fun i => rank F (outgoing E r hr (n-i) i)) (Finset.mem_Icc.mpr (by omega))

theorem incoming_le (q r : ℤ) (hr : 2 ≤ r) :
    rank F (incoming E r hr (n-q) q) ≤ outgoingSum F E a (n-1) := by
  rw [in_out]
  exact outgoing_le F E a _ l _ r hr
end Oka.Grauert.Hyper.Numeric
