module

public import ANNS.ChapterIII.RegularPartition

/-! # ANNS III.2.96. Products and exact local splitting of partitions of unity. -/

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
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}
open OrientedAtlasIntegral
variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}
  {P Q : ι → Model p → ℝ} {b : ι → Model p → ℂ} {M : ℝ}
variable {κ : Type} {c : κ → OpenPartialHomeomorph X (Model p)}

namespace Division

variable (P Q : Division c)

def pair (k : P.Index × Q.Index) (x : X) :=
  P.weight k.1 x * Q.weight k.2 x

theorem pair_weights : Weights (fun k : P.Index × Q.Index => c (P.point k.1))
    (P.pair Q) := by
  have h₁ := P.weights
  have h₂ := Q.weights
  have hn (k : P.Index × Q.Index) (x : X) : 0 ≤ P.pair Q k x :=
    mul_nonneg (h₁.nonneg k.1 x) (h₂.nonneg k.2 x)
  refine ⟨fun k => (h₁.continuous k.1).mul (h₂.continuous k.2),
    fun k => (h₁.compact k.1).mul_right (f' := Q.weight k.2),
    fun k => tsupport_mul_subset_left.trans (h₁.inside k.1), hn, ?_⟩
  intro s x
  have hs : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun k hk => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hk,Finset.mem_image_of_mem _ hk⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => hn k x)).trans
  rw [Finset.sum_product]
  apply le_trans _ (h₁.partialSum (s.image Prod.fst) x)
  apply Finset.sum_le_sum
  intro i _
  simp only [pair,← Finset.mul_sum]
  exact mul_le_of_le_one_right (h₁.nonneg _ _) (h₂.partialSum _ _)

theorem split (i : P.Index) (f : Model p → ℂ)
    (hf : LocallyIntegrableOn f (c (P.point i)).target volume) :
    chartIntegral (c (P.point i)) volume f (P.weight i) =
      ∑' j, chartIntegral (c (P.point i)) volume f (P.pair Q (i,j)) := by
  obtain ⟨s,h0,h1⟩ := Q.active (P.weights.compact i).isCompact
  let e := c (P.point i)
  have hu (j : Q.Index) := chart_weight_integrable volume e f hf (P.pair Q (i,j))
    ((P.pair_weights Q).continuous _) ((P.pair_weights Q).compact _)
    ((P.pair_weights Q).inside _)
  have he (j) (hj : j ∉ s) : chartIntegral e volume f (P.pair Q (i,j)) = 0 := by
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : P.weight i (e.symm z) = 0
    · simp [pair,hz]
    simp [pair,h0 j hj _ (subset_tsupport _ hz)]
  rw [tsum_eq_sum he]
  unfold chartIntegral
  rw [← integral_finsetSum _ (fun j _ => hu j)]
  apply setIntegral_congr_fun e.open_target.measurableSet
  intro z _
  by_cases hz : P.weight i (e.symm z) = 0
  · simp [pair,hz,show P.weight i ((c (P.point i)).symm z) = 0 from hz]
  have hh : ∑ j ∈ s, Q.weight j (e.symm z) = 1 :=
    h1 _ (subset_tsupport _ hz)
  simp only [pair,← Finset.sum_smul,← Finset.mul_sum,hh,mul_one]
  rfl

end Division

end ANNS.ChapterIII.RegularIntegration


