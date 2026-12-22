module

public import ANNS.ChapterIII.DiskEquationBarrier

/-! # ANNS III.2.88. Extending a smaller germ while preserving an ambient upper bound. -/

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

theorem open_order (hk : IsCompact K) (hi : K ⊆ A) (hu : ∀ z ∈ A, CPS u z)
    (hv : Allowed K u v) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ Allowed (closure U) u v := by
  let S := {z | CPS v z ∧ CPS u z ∧ v z < u z}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨h₁,h₂,h₃⟩
    exact h₁.near.and (h₂.near.and (h₁.cont.eventually_lt h₂.cont h₃))
  obtain ⟨U,ho,hkU,hU⟩ := normal_exists_closure_subset hk.isClosed hs
    (fun z hz => ⟨(hv z hz).1,hu z (hi hz),(hv z hz).2⟩)
  exact ⟨U,ho,hkU,fun _ hz => ⟨(hU hz).1,(hU hz).2.2⟩⟩

theorem paste_below (ha : IsCompact A) (hk : IsCompact K) (hi : K ⊆ A)
    (hb : Barriers A K) (hu : ∀ z ∈ A, CPS u z) (hv : Allowed K u v) :
    ∃ w : H n → ℝ, (∀ z ∈ A, CPS w z ∧ w z ≤ u z) ∧ EqOn w v K := by
  obtain ⟨U,ho,hkU,hU⟩ := open_order hk hi hu hv
  let C := (A ∩ closure U) ∩ Uᶜ
  have hc : IsCompact C := (ha.inter_right isClosed_closure).inter_right ho.isClosed_compl
  have hca : C ⊆ A := fun _ hz => hz.1.1
  have c₁ : ContinuousOn v C := fun _ hz => (hU _ hz.1.2).1.cont.continuousWithinAt
  have c₂ : ContinuousOn u C := fun _ hz => (hu _ (hca hz)).cont.continuousWithinAt
  obtain ⟨ε,hε,hgap⟩ := uniform_gap hc c₁.upperSemicontinuousOn c₂.lowerSemicontinuousOn
    fun _ hz => (hU _ hz.1.2).2
  have c₃ : ContinuousOn (u-v) K := fun _ hz =>
    ((hu _ (hi hz)).cont.sub (hv _ hz).1.cont).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.bddAbove_image c₃
  obtain ⟨φ,hφ,he,he'⟩ := hb C hc hca (fun _ hz he => hz.2 (hkU he))
    (-(|M|+1)) (-ε) (by linarith [abs_nonneg M]) (neg_lt_zero.mpr hε)
  refine ⟨patch U (u+φ) v,?_,?_⟩
  · intro z hz
    refine ⟨patch_germ ho subset_closure isClosed_closure
      ((hu _ hz).add (hφ _ hz).1) (fun h => (hU _ h).1) ?_,?_⟩
    · intro h₁ h₂
      have hz' : z ∈ C := ⟨⟨hz,h₁⟩,h₂⟩
      rw [Pi.add_apply]
      linarith [hgap z hz',he' z hz']
    have hd : (u+φ) z ≤ u z := add_le_of_nonpos_right (hφ _ hz).2
    unfold patch
    split_ifs with h
    · exact max_le hd (hU _ (subset_closure h)).2.le
    exact hd
  intro z hz
  rw [patch,ite_eq_left (hkU hz),Pi.add_apply,he z hz]
  have hm : u z - v z ≤ M := hM (mem_image_of_mem _ hz)
  exact max_eq_right (by linarith [le_abs_self M])

end ANNS.ChapterIII.DiskExtension
