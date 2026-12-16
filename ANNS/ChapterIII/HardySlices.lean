module

public import ANNS.ChapterIII.HardyExtendible
public import ANNS.ChapterIII.HardyRealization

/-! # ANNS III.1, formula (113). Norm, uniform L² slices, and the completion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} {U : Set E} {r ρ : ℝ} {f g : E × W ι → ℂ}

open UniformSpace

omit [NormedSpace ℂ E] in
theorem norm_sup_of_dense [CompactSpace ↥K] (F : C(↥K,L2 ι)) (i : U ⊆ K)
    (hU : U.Nonempty) (hd : K ⊆ closure U) :
    ‖F‖ = ⨆ x : U, ‖F (Set.inclusion i x)‖ := by
  let _ := hU.to_subtype
  let B (x : U) := ‖F (Set.inclusion i x)‖
  have h (x : U) : B x ≤ ‖F‖ := F.norm_coe_le_norm _
  have hb : BddAbove (Set.range B) := ⟨‖F‖,Set.forall_mem_range.mpr h⟩
  have h0 : 0 ≤ ⨆ x, B x := (norm_nonneg _).trans (le_ciSup hb (Classical.arbitrary _))
  refine le_antisymm ((F.norm_le h0).mpr fun x ↦ ?_) (ciSup_le h)
  exact ((denseRange_inclusion_iff i).mpr hd).induction_on x
    (isClosed_le F.continuous.norm continuous_const) fun y ↦ le_ciSup hb y

theorem formula_113 [CompactSpace ↥(closure U)] (hr : 0 < r)
    (hU : U.Nonempty) (hf : RegularOn (closure U) r f) :
    ‖ofAnalytic hr hf‖ = ⨆ x : U, Real.sqrt (energy r (fun w ↦ f (x.val,w))) := by
  rw [← Submodule.norm_coe,norm_sup_of_dense _ subset_closure hU (Subset.refl _)]
  refine iSup_congr fun x ↦ ?_
  have hs := trace_sq hr.le (slice_regular hf (subset_closure x.property))
  rw [← hs,Real.sqrt_sq (norm_nonneg _)]
  rfl

variable {hr : 0 < r} [CompactSpace ↥K]

abbrev X (K : Set E) [CompactSpace ↥K] (ι : Type) [Fintype ι] (hr : 0 < r) :=
  Completion (A K ι hr)

/-- A vector in the completion has a continuous family of boundary L² values. -/
def toSlices (K : Set E) [CompactSpace ↥K] (ι : Type) [Fintype ι] (hr : 0 < r) :
    X K ι hr →L[ℂ] C(↥K,L2 ι) :=
  (extendible K ι hr).subtypeL.extend Completion.toComplL

theorem toSlices_coe (a : A K ι hr) : toSlices K ι hr (a : X K ι hr) = a.val :=
  (extendible K ι hr).subtypeL.extend_eq (e := Completion.toComplL)
    Completion.denseRange_coe (Completion.isUniformInducing_coe _) a

theorem norm_toSlices (x : X K ι hr) : ‖toSlices K ι hr x‖ = ‖x‖ := by
  refine Completion.induction_on x (isClosed_eq (toSlices K ι hr).continuous.norm Completion.continuous_extension) ?_
  intro a
  rw [toSlices_coe,Completion.norm_coe,Submodule.norm_coe]

theorem toSlices_injective : Function.Injective (toSlices K ι hr) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have h0 : ∀ y : X K ι hr, ‖y‖ = 0 → y = 0 := fun y ↦ (norm_eq_zero (a := y)).mp
  apply h0
  rw [← norm_toSlices x,h,norm_zero]

theorem norm_completion (x : X K ι hr) (i : U ⊆ K) (hU : U.Nonempty) (hd : K ⊆ closure U) :
    ‖x‖ = ⨆ y : U, ‖toSlices K ι hr x (Set.inclusion i y)‖ :=
  (norm_toSlices _).symm.trans (norm_sup_of_dense _ i hU hd)

theorem slices_mem (x : X K ι hr) (y : K) : toSlices K ι hr x y ∈ hilbert ι r := by
  refine Completion.induction_on x (hilbert_closed.preimage (by fun_prop)) ?_
  intro a
  rw [toSlices_coe]
  refine Hardy.induction (p := fun b : A K ι hr ↦ b.val y ∈ hilbert ι r) a ?_
  exact fun _ hf ↦ trace_mem hr.le (slice_regular hf y.property)

theorem slices_uniform {a : ℕ → A K ι hr} {x : X K ι hr}
    (ha : Tendsto (fun n ↦ (a n : X K ι hr)) atTop (𝓝 x)) :
    TendstoUniformly (fun n ↦ ⇑(a n).val) (toSlices K ι hr x) atTop := by
  have h := ((toSlices K ι hr).continuous.tendsto x).comp ha
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (by simpa only [Function.comp_def,toSlices_coe] using h)

end ANNS.ChapterIII.Hardy
