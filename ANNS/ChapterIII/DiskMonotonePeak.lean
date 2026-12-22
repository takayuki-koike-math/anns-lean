module

public import ANNS.ChapterIII.DiskPerronPatch

/-! # ANNS III.2.88. Keeping strict bounds under decreasing approximation on two compact sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
open Plurisubharmonic.Strict AnalyticGeometry.Exhaustion
open scoped ComplexConjugate

variable {G : ℕ → H n → ℝ}

theorem compact_monotone (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hc : ∀ j, ContinuousOn (G j) K) (hd : ∀ z ∈ K, Antitone (fun j => G j z))
    (he : ∀ z ∈ K, (⨅ j,Plane.ofReal (G j) z) < (h z : WithBot ℝ)) :
    ∃ j : ℕ, ∀ i ≥ j, ∀ z ∈ K, G i z < h z := by
  refine hk.induction_on (p := fun A => ∃ j : ℕ, ∀ i ≥ j, ∀ z ∈ A, G i z < h z) ?_ ?_ ?_ ?_
  · exact ⟨0,by simp⟩
  · rintro _ _ hi ⟨j,hj⟩
    exact ⟨j,fun _ h _ hz => hj _ h _ (hi hz)⟩
  · rintro _ _ ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨max i j,?_⟩
    rintro k hk z (hz|hz)
    · exact hi _ ((le_max_left _ _).trans hk) z hz
    exact hj _ ((le_max_right _ _).trans hk) z hz
  intro z hz
  obtain ⟨j,hj⟩ := (ciInf_lt_iff (OrderBot.bddBelow _)).mp (he _ hz)
  have hlt : G j z < h z := WithBot.coe_lt_coe.mp hj
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  refine ⟨{y | y ∈ K ∧ G j y < h y},?_,j,fun i hi y hy =>
    (hd y hy.1 hi).trans_lt hy.2⟩
  filter_upwards [self_mem_nhdsWithin,hc j z hz (Iio_mem_nhds hb),
    hh z hz b hb'] with y hy hy' hby using ⟨hy,lt_trans hy' hby⟩

theorem approx_peak (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hx : x ∈ K) (hw : IsCompact W) (hv : LowerSemicontinuousOn v W)
    (hc : ∀ j, ContinuousOn (G j) K) (hd : ∀ z ∈ K, Antitone (fun j => G j z))
    (hwi : W ⊆ K) (he : EqOn (fun z => ⨅ j,Plane.ofReal (G j) z) f K)
    (hl : ∀ z ∈ K, f z < (h z : WithBot ℝ))
    (hl' : ∀ z ∈ W, f z < (v z : WithBot ℝ)) :
    ∃ j : ℕ, ∃ δ : ℝ, f x < (↑(G j x + δ) : WithBot ℝ) ∧
      (∀ z ∈ K, G j z + δ < h z) ∧ ∀ z ∈ W, G j z + δ < v z := by
  obtain ⟨i,hi⟩ := compact_monotone hk hh hc hd (fun z hz => by
    rw [show (⨅ j,Plane.ofReal (G j) z) = f z from he hz];exact hl _ hz)
  have hc' := fun j => (hc j).mono hwi
  obtain ⟨k,hk'⟩ := compact_monotone hw hv hc' (fun _ hz => hd _ (hwi hz)) (fun z hz => by
    rw [show (⨅ j,Plane.ofReal (G j) z) = f z from he (hwi hz)];exact hl' _ hz)
  let j := max i k
  obtain ⟨δ,hδ,hb⟩ := uniform_gap hk (hc j).upperSemicontinuousOn hh (hi _ (le_max_left _ k))
  obtain ⟨ε,hε,hb'⟩ := uniform_gap hw (hc' j).upperSemicontinuousOn hv (hk' _ (le_max_right i _))
  refine ⟨j,min δ ε,?_,fun z hz =>
    lt_of_le_of_lt (add_le_add_right (min_le_left _ _) _) (hb z hz),fun z hz =>
    lt_of_le_of_lt (add_le_add_right (min_le_right _ _) _) (hb' z hz)⟩
  rw [← he hx]
  exact (ciInf_le (OrderBot.bddBelow _) j).trans_lt
    (WithBot.coe_lt_coe.mpr (lt_add_of_pos_right _ (lt_min hδ hε)))

end ANNS.ChapterIII.DiskExtension
