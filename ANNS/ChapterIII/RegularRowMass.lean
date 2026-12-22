module

public import ANNS.ChapterIII.RegularProjectionVolume
public import ANNS.ChapterIII.FiberTransfer

/-! # ANNS III.2.96. Bounding the mass of a transverse count. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}

theorem row_bound {g : X → ℂ} (hg : HasSum g c)
    (hk : Few (Function.support g) k) (hb : ∀ x, ‖g x‖ ≤ 1) : ‖c‖ ≤ (k : ℝ) := by
  let s := hk.1.toFinset
  have he : c = ∑ x ∈ s, g x := by
    apply hg.unique
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    exact not_not.mp fun h => hx (hk.1.mem_toFinset.mpr h)
  rw [he]
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ 1 fun x _ => hb x)
  rw [nsmul_eq_mul,mul_one]
  have hs : s.card ≤ k := by
    simpa only [s,← Set.ncard_eq_toFinset_card] using hk.2
  exact_mod_cast hs

variable [MeasurableSpace Y] {μ : Measure Y}

theorem mass_from_count {G : Y → X → ℂ} (hg : SumIntegral μ G c)
    (hm : μ T ≠ ⊤) (ht : MeasurableSet T)
    (hs : ∀ y, Few (Function.support (G y)) k)
    (hb : ∀ y x, ‖G y x‖ ≤ 1) (ho : ∀ y ∉ T, G y = 0) :
    ‖c‖ ≤ (k:ℝ) * μ.real T := by
  obtain ⟨g,hi,h,rfl⟩ := hg
  have he : T.indicator g =ᵐ[μ] g := by
    filter_upwards [h] with y hy
    by_cases hy' : y ∈ T
    · exact Set.indicator_of_mem hy' _
    rw [indicator_of_notMem hy']
    rw [ho y hy'] at hy
    exact hy.unique hasSum_zero |>.symm
  rw [← integral_congr_ae he,integral_indicator ht]
  refine norm_setIntegral_le_of_norm_le_const_ae (lt_top_iff_ne_top.mpr hm) ?_
  filter_upwards [ae_restrict_of_ae h] with y hy using row_bound hy (hs y) (hb y)

theorem mass_of_row (h : SumIntegral μ (row S π w) c)
    (hm : μ T ≠ ⊤) (ht : MeasurableSet T)
    (hs : ∀ y, Few {x | x ∈ S ∧ π x = y ∧ w x ≠ 0} k)
    (hb : ∀ x ∈ S, ‖w x‖ ≤ 1) (ho : ∀ x ∈ S, w x ≠ 0 → π x ∈ T) :
    ‖c‖ ≤ (k:ℝ) * μ.real T := by
  apply mass_from_count h hm ht (fun y => (hs y).mono fun _ h => row_mem h)
  · intro y x
    unfold row
    split_ifs with e
    · exact hb _ e.1
    simp
  intro y hy
  funext x
  by_contra hn
  obtain ⟨hx,hx',h⟩ := row_mem hn
  exact hy (hx' ▸ ho _ hx h)

end ANNS.ChapterIII.RegularIntegration

