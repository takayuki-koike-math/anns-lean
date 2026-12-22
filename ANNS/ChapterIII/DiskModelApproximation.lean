module

public import ANNS.ChapterIII.DiskLowerPasting

/-! # ANNS III.2.88. Decreasing approximation and extension on a fixed neighborhood. -/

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
variable {ι : Type} [Fintype ι] {F : ι → H n → ℂ} {A C : Set (H n)} {r a : ℝ}

structure CompactModel (K A : Set (H n)) (p : H n) (r : ℝ) : Prop where
  compact : IsCompact A
  compactK : IsCompact K
  subset : K ⊆ A
  size : ∀ z ∈ K, distanceSq p z ≤ r
  analytic : ∀ z ∈ K, distanceSq p z < r → AnalyticSetAt K z
  barriers : Barriers A K

def Major (A K : Set (H n)) (f : H n → WithBot ℝ) (u : H n → ℝ) : Prop :=
  (∀ z ∈ A, CPS u z) ∧ ∀ z ∈ K, f z < (u z : WithBot ℝ)

theorem CompactModel.step (Hc : CompactModel K A p r) (hf : Weak K f)
    (hh : LowerSemicontinuousOn h K) (hl : ∀ z ∈ K, f z < (h z : WithBot ℝ))
    (hu : Major A K f u) :
    ∃ w, Major A K f w ∧ (∀ z ∈ A, w z ≤ u z) ∧ ∀ z ∈ K, w z < h z := by
  have hc : ContinuousOn u K := fun z hz => (hu.1 z (Hc.subset hz)).cont.continuousWithinAt
  have he (z) (hz : z ∈ K) : f z < (↑(min (u z) (h z)) : WithBot ℝ) := by
    rw [WithBot.coe_min]
    exact lt_min (hu.2 z hz) (hl z hz)
  obtain ⟨v,hv,hfv⟩ := weak_interpolate Hc.compactK (hc.lowerSemicontinuousOn.inf hh)
    hf he Hc.size Hc.analytic
  have h' : Allowed K u v := fun _ hz => ⟨(hv _ hz).1, (lt_min_iff.mp (hv _ hz).2).1⟩
  obtain ⟨w,hw,he'⟩ := paste_below Hc.compact Hc.compactK Hc.subset Hc.barriers hu.1 h'
  exact ⟨w,⟨fun _ hz => (hw _ hz).1,fun z hz => by rw [he' hz]; exact hfv z hz⟩,
    fun _ hz => (hw _ hz).2,fun z hz => by rw [he' hz];exact (lt_min_iff.mp (hv z hz).2).2⟩

theorem CompactModel.approximation (Hc : CompactModel K A p r) (hf : Weak K f) :
    ∃ G : ℕ → H n → ℝ, (∀ j, ∀ z ∈ A, CPS (G j) z) ∧
      (∀ z ∈ A, Antitone (fun j => G j z)) ∧
      EqOn (fun z => ⨅ j,Plane.ofReal (G j) z) f K := by
  obtain ⟨M,hM⟩ := upper_constant Hc.compactK hf.upper
  obtain ⟨h,hh,hl,ht⟩ := obstacles Hc.compactK hf.upper
  let S := {u : H n → ℝ // Major A K f u}
  let c : S := ⟨fun _ => M,fun _ _ => cps_const _ _,hM⟩
  have hs (j : ℕ) (s : S) :
      ∃ t : S, (∀ z ∈ A, t.val z ≤ s.val z) ∧ ∀ z ∈ K, t.val z < h j z := by
    obtain ⟨w,hw,hw',hw''⟩ := Hc.step hf (hh j) (hl j) s.property
    exact ⟨⟨w,hw⟩,hw',hw''⟩
  choose stepFn hn using hs
  let g : ℕ → S := Nat.rec c stepFn
  refine ⟨fun j => (g j).val,fun j => (g j).property.1,?_,?_⟩
  · exact fun z hz => antitone_nat_of_succ_le (fun j => (hn j (g j)).1 z hz)
  intro z hz
  refine le_antisymm ?_ (le_ciInf fun j => ((g j).property.2 z hz).le)
  by_contra! hlt
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hlt)
  obtain ⟨j,hj⟩ := ht z hz a (hlt.trans_eq ha.symm)
  have he : (g (j+1)).val z < a := ((hn j (g j)).2 z hz).trans hj
  have he' : (↑a : WithBot ℝ) ≤ (↑((g (j+1)).val z) : WithBot ℝ) :=
    ha.trans_le (ciInf_le (OrderBot.bddBelow _) (j+1))
  exact he.not_ge (WithBot.coe_le_coe.mp he')

theorem CompactModel.extension (Hc : CompactModel K A p r) (hf : Weak K f)
    (ho : IsOpen U) (hi : U ⊆ A) :
    ∃ g : H n → WithBot ℝ, Psh U g ∧ EqOn g f K := by
  obtain ⟨G,hg,hd,he⟩ := Hc.approximation hf
  exact ⟨_,decreasing (F := fun j => Plane.ofReal (G j)) ho
    (fun j => locality (fun z hz => (hg j z (hi hz)).1))
    (fun z hz _ _ hj => WithBot.coe_le_coe.mpr (hd z (hi hz) hj)),he⟩

end ANNS.ChapterIII.DiskExtension
