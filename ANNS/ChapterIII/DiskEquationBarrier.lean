module

public import ANNS.ChapterIII.DiskTruncateLog

/-! # ANNS III.2.88. Barriers with independent bounds on and off the zero set. -/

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

/-- A barrier with specified depth on the zero set and arbitrarily small
loss on a prescribed compact subset of its complement. -/
def Barriers (A K : Set (H n)) : Prop :=
  ∀ C : Set (H n), IsCompact C → C ⊆ A → (∀ z ∈ C, z ∉ K) →
    ∀ a b : ℝ, a < 0 → b < 0 →
      ∃ u : H n → ℝ, (∀ z ∈ A, CPS u z ∧ u z ≤ 0) ∧
        (∀ z ∈ K, u z = a) ∧ (∀ z ∈ C, b < u z)

theorem barriers_of_equations (ha : IsCompact A) (hi : K ⊆ A)
    (ho : IsOpen U) (hau : A ⊆ U) (hf : ∀ i, AnalyticOnNhd ℂ (F i) U)
    (he : ∀ z ∈ A, z ∈ K ↔ ∀ i, F i z = 0) : Barriers A K := by
  intro C hc hca hn a b h₁ h₂
  obtain ⟨M,hM⟩ := upper_constant ha ((poleSum_psh ho hf).upper.mono hau)
  have hne : ∀ z ∈ C, normSum F z ≠ 0 :=
    fun z hz h => hn z hz ((he _ (hca hz)).mpr (sumSq_zero.mp h))
  have hl : ContinuousOn (Real.log ∘ normSum F) C :=
    ((normSum_cont hf).mono (hca.trans hau)).log hne
  obtain ⟨m,hm⟩ := hc.bddBelow_image hl
  obtain ⟨t,ht,ht'⟩ := small_multiple (a := m-M) h₂
  let B := M + a/t
  let v := cut B (poleSum F)
  refine ⟨fun z => t * (v z + -M),?_,?_,?_⟩
  · intro z hz
    refine ⟨((cps_trunc_log ho hf B (hau hz)).add (cps_const _ _)).mul ht,?_⟩
    have hB : B < M := add_lt_of_neg_right _ (div_neg_of_neg_of_pos h₁ ht)
    have hv : v z < M := cut_lt.mpr ⟨hB,hM _ hz⟩
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
  · intro z hz
    have hp : poleSum F z = ⊥ := pole.mpr ((he _ (hi hz)).mp hz)
    have hv : v z = B := by simp [v,cut,hp]
    change t * (v z + -M) = a
    rw [hv]
    unfold B
    rw [show M + a/t + -M = a/t by ring,mul_div_cancel₀ _ ht.ne']
  intro z hz
  have hs : m ≤ Real.log (normSum F z) := hm (mem_image_of_mem _ hz)
  have hv : m ≤ v z := hs.trans (trunc_lower (hne _ hz) B)
  exact ht'.trans_le (mul_le_mul_of_nonneg_left (by linarith) ht.le)

end ANNS.ChapterIII.DiskExtension

