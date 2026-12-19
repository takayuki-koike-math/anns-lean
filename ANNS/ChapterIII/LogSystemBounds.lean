module

public import ANNS.ChapterIII.LelongOrder
public import ANNS.ChapterIII.LogAtlasPotentials

/-! # ANNS III.2.104. Finite holomorphic systems, norms, poles and the minimum order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder Poles
open scoped ENat Weierstrass
variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {k m : ℕ} {f : E → ℂ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {g : ι → E → ℂ} {p : κ → E → ℂ}

/-- Logarithm of the squared norm of a system, with value minus infinity at its zeros. -/
def system {X : Type} (g : ι → X → ℂ) (x : X) : WithBot ℝ := potential (fun i ↦ g i x)

theorem system_pole {X : Type} (g : ι → X → ℂ) (x : X) :
    system g x = ⊥ ↔ ∀ i,g i x = 0 := Poles.pole

theorem sq_le_sumSq (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ sumSq v :=
  Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem single_le_potential (v : ι → ℂ) (i : ι) : single (v i) ≤ potential v := by
  by_cases hz : v i = 0
  · simp [single,hz]
  have hp := pow_pos (norm_pos_iff.mpr hz) 2
  have h := sq_le_sumSq v i
  rw [single,ite_eq_right hz,potential,ite_eq_right (hp.trans_le h).ne',WithBot.coe_le_coe]
  exact Real.log_le_log hp h

theorem potential_le {v : ι → ℂ} {b : ℝ} (hle : sumSq v ≤ Real.exp b) :
    potential v ≤ (b : WithBot ℝ) := by
  by_cases hz : sumSq v = 0
  · simp [potential,hz]
  rw [potential,ite_eq_right hz,WithBot.coe_le_coe]
  exact (Real.log_le_iff_le_exp ((sumSq_nonneg v).lt_of_ne (Ne.symm hz))).mpr hle

theorem min_order {w : ι → ℕ∞} (hw : ∃ i,w i ≠ ⊤) :
    ∃ k : ℕ,(⨅ i,w i) = k ∧ ∃ j,w j = k := by
  obtain ⟨i,hi⟩ := hw
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ w ⟨i,Finset.mem_univ _⟩
  have he := (hj i (Finset.mem_univ _)).trans_lt (lt_top_iff_ne_top.mpr hi)
  refine ⟨(w j).toNat,?_,j,(ENat.natCast_toNat he.ne).symm⟩
  rw [ENat.natCast_toNat he.ne]
  exact le_antisymm (iInf_le _ j) (le_iInf fun k ↦ hj k (Finset.mem_univ _))

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
