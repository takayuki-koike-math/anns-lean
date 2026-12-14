module

public import ANNS.ChapterI.GermExpansion
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # The injective Taylor homomorphism into the formal power series ring
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.HolomorphicGerm

open PowerSeries
variable {c : ℂ} {f g : ℂ → ℂ} {P Q : PowerSeries ℂ}

theorem coefficients_exist (a : O c) : ∃ P : PowerSeries ℂ,
    ∀ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c), germ hf = a → Expands c f P := by
  obtain ⟨f,hf,rfl⟩ := represent a
  obtain ⟨P,hP⟩ := expansion_exists hf
  refine ⟨P,?_⟩
  intro g hg he
  have h := (germ_eq hg hf).mp he
  filter_upwards [hP,h] with z hz hz' using hz' ▸ hz

def coefficients (a : O c) : PowerSeries ℂ := (coefficients_exist a).choose

theorem expand (hf : AnalyticAt ℂ f c) : Expands c f (coefficients (germ hf)) :=
  (coefficients_exist _).choose_spec hf rfl

theorem coefficients_eq (hf : AnalyticAt ℂ f c) (h : Expands c f P) :
    coefficients (germ hf) = P := (expand hf).unique h EventuallyEq.rfl

theorem expands_constant (c b : ℂ) : Expands c (fun _ ↦ b) (C b) := by
  apply Eventually.of_forall
  intro z
  convert hasSum_ite_eq (0 : ℕ) b using 1
  funext n
  by_cases hn : n = 0 <;> simp [term,coeff_C,hn]

theorem expands_w (c : ℂ) : Expands c (fun z ↦ z-c) X := by
  apply Eventually.of_forall
  intro z
  convert hasSum_ite_eq (1 : ℕ) (z-c) using 1
  funext n
  by_cases hn : n = 1 <;> simp [term,coeff_X,hn]

def taylor (c : ℂ) : O c →+* PowerSeries ℂ where
  toFun := coefficients
  map_zero' := by
    rw [← germ_zero]
    exact (coefficients_eq _ (expands_constant c 0)).trans (map_zero _)
  map_one' := by
    rw [← germ_one]
    exact (coefficients_eq _ (expands_constant c 1)).trans (map_one _)
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := represent a
    obtain ⟨g,hg,rfl⟩ := represent b
    rw [← germ_add]
    exact coefficients_eq _ ((expand hf).add (expand hg))
  map_mul' a b := by
    obtain ⟨f,hf,rfl⟩ := represent a
    obtain ⟨g,hg,rfl⟩ := represent b
    rw [← germ_mul]
    exact coefficients_eq _ ((expand hf).mul (expand hg))

theorem taylor_w : taylor c (w c) = X := coefficients_eq _ (expands_w c)

theorem taylor_constant (b : ℂ) :
    taylor c (germ (f := fun _ ↦ b) analyticAt_const) = C b :=
  coefficients_eq _ (expands_constant c b)

theorem taylor_injective (c : ℂ) : Injective (taylor c) := by
  intro a b he
  obtain ⟨f,hf,rfl⟩ := represent a
  obtain ⟨g,hg,rfl⟩ := represent b
  have h : Expands c f (taylor c (germ hf)) := expand hf
  rw [he] at h
  exact (germ_eq _ _).mpr (h.determine (expand hg))

instance (c : ℂ) : IsDomain (O c) := Function.Injective.isDomain (taylor c) (taylor_injective c)

theorem w_ne_zero (c : ℂ) : w c ≠ 0 := by
  intro h
  exact PowerSeries.X_ne_zero (R := ℂ) (taylor_w.symm.trans
    ((congrArg (taylor c) h).trans (map_zero _)))

theorem w_not_unit (c : ℂ) : ¬ IsUnit (w c) := by
  intro h
  have hu := (h.map (taylor c)).map (constantCoeff (R := ℂ))
  rw [taylor_w,constantCoeff_X] at hu
  exact not_isUnit_zero hu

end ANNS.HolomorphicGerm
