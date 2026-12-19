module

public import ANNS.ChapterIII.MatrixDensityBound

/-! # ANNS III.2.104. Positive Lelong number excludes even continuous coefficients in a neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}


open LelongNumber
variable {S T : CoeffCurrent Ω}

open Strict
variable {B : ℝ} {A : Fin n → Fin n → H n → ℂ}


variable {a : H n → Matrix (Fin n) (Fin n) ℂ}

def ContinuousAtCurrent (S : CoeffCurrent Ω) (x : H n) : Prop :=
  ∃ V : Opens (H n),∃ hv : V ≤ Ω,x ∈ V ∧
    ∃ a,ContinuousEntries V a ∧ restrict hv S = densityCurrent V a

def SmoothAtCurrent (S : CoeffCurrent Ω) (x : H n) : Prop :=
  ∃ V : Opens (H n),∃ hv : V ≤ Ω,x ∈ V ∧
    ∃ a,SmoothMatrix V a ∧ restrict hv S = densityCurrent V a

theorem SmoothAtCurrent.continuous (hs : SmoothAtCurrent S x) : ContinuousAtCurrent S x := by
  obtain ⟨V,hv,hx,a,ha,he⟩ := hs
  exact ⟨V,hv,hx,a,fun i j ↦ (ha i j).continuousOn,he⟩

theorem ContinuousEntries.bound (ha : ContinuousEntries V a) (hx : x ∈ V) :
    ∃ W : Opens (H n),W ≤ V ∧ x ∈ W ∧ DominatedEntries (densityCurrent W a) := by
  let B := 1 + ∑ i,∑ j,‖a x i j‖
  have hb : 0 < B := by unfold B; positivity
  have hg (i j) : ‖a x i j‖ < B := by
    refine lt_of_le_of_lt ?_ (lt_add_of_pos_left _ zero_lt_one)
    exact (Finset.single_le_sum (f := fun k ↦ ‖a x i k‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k ↦ ∑ l,‖a x k l‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))
  have hh : ∀ᶠ z in 𝓝 x,∀ i j,‖a z i j‖ < B :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      ((ha i j).continuousAt (V.isOpen.mem_nhds hx)).norm.eventually (gt_mem_nhds (hg i j))
  obtain ⟨D,hd,ho,hm⟩ := _root_.mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hh)
  have hi : (⟨D,ho⟩ : Opens (H n)) ≤ V := fun _ hz ↦ (hd hz).1
  exact ⟨⟨D,ho⟩,hi,hm,density_dominated (fun i j ↦ (ha i j).mono hi)
    hb (fun _ hz i j ↦ ((hd hz).2 i j).le)⟩

theorem HasAt.finite_of_continuous [NeZero n] (hs : HasAt S u x)
    (hc : ContinuousAtCurrent S x) : u x ≠ ⊥ := by
  obtain ⟨U,hi,hx,hu,he⟩ := hs
  obtain ⟨V,hj,hy,a,ha,hg⟩ := hc
  let W := U ⊓ V
  have hw : ContinuousEntries W a := fun i j ↦ (ha i j).mono inter_subset_right
  obtain ⟨D,hd,hm,hb⟩ := hw.bound ⟨hx,hy⟩
  have hd' : D ≤ U := hd.trans inf_le_left
  have hd'' : D ≤ V := hd.trans inf_le_right
  have hp : HasPotential (densityCurrent D a) u := by
    refine ⟨hu.mono hd',?_⟩
    rw [← density_restrict hd'' ha,← hg,← restrict_current hd' hu,← he,
      restrict_trans,restrict_trans]
  exact hp.finite_of_dominated hm hb

theorem HasAt.zero_of_continuous [NeZero n] (hs : HasAt S u x)
    (hc : ContinuousAtCurrent S x) : lelong S x = 0 := by
  rw [hs.lelong_eq,zero_at_finite hs.valid (hs.finite_of_continuous hc),mul_zero]

theorem HasAt.not_smooth [NeZero n] (hs : HasAt S u x) (hp : 0 < lelong S x) :
    ¬ SmoothAtCurrent S x := fun h ↦ hp.ne' (hs.zero_of_continuous h.continuous)

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
