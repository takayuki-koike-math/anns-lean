module

public import ANNS.ChapterIII.LogSystemBounds

/-! # ANNS III.2.104. Analytic equations for a prescribed lower bound on the order of a holomorphic germ -/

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

def diagonalJet (j : ℕ) (v : E) (f : E → ℂ) (z : E) : ℂ :=
  iteratedFDeriv ℂ j f z (fun _ ↦ v)

omit [FiniteDimensional ℂ E] in
theorem jet_analytic (hf : AnalyticOnNhd ℂ f D) (j : ℕ) (v : E) :
    AnalyticOnNhd ℂ (diagonalJet j v f) D := by
  let l : (E [×j]→L[ℂ] ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun A ↦ A (fun _ ↦ v)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let L := l.mkContinuous (∏ _ : Fin j,‖v‖) (fun A ↦ by
    rw [mul_comm]; exact A.le_opNorm (fun _ ↦ v))
  intro z hz
  exact (L.analyticAt _).comp (hf.iteratedFDeriv j z hz)

theorem jet_order (hf : AnalyticAt ℂ f x) :
    (k:ℕ∞) ≤ pointOrder (Oka.germAt f x hf) ↔
      ∀ j < k,∀ v, diagonalJet j v f x = 0 := by
  let g := fun z ↦ f (z+x)
  have hg : AnalyticAt ℂ g 0 :=
    hf.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add x)
  obtain ⟨P,hP⟩ := hg
  have hj (j : ℕ) (v : E) :
      diagonalJet j v f x = (j.factorial : ℂ) * P j (fun _ ↦ v) := by
    have h : iteratedFDeriv ℂ j g 0 = iteratedFDeriv ℂ j f x := by
      rw [show g = fun z ↦ f (z+x) from rfl,iteratedFDeriv_comp_add_right,zero_add]
    obtain ⟨r,hh⟩ := hP
    rw [diagonalJet,← h,hh.iteratedFDeriv_eq_sum_of_completeSpace]
    simp [Fintype.card_perm]
  change (k:ℕ∞) ≤ pointOrder (ofFun g hP.analyticAt) ↔ _
  rw [maximal_power,mem_iff_series hP]
  simp [hj,Nat.factorial_ne_zero]

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
