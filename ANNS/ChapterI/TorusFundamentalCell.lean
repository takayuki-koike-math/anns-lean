module

public import ANNS.ChapterI.TorusMollifierConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # I.8.38: actual Haar measure and Lp norms on a torus fundamental cell

Every translated half-open unit cube maps to the period-one torus by a
measure-preserving map. Thus a torus Lp class has an actual Lp lift on each
cell. The ambient Euclidean lift is not asserted globally Lp.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ENNReal

namespace ANNS.TorusL2
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def cell {n : ℕ} (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i ↦ Ioc (a i) (a i+1))

theorem cell_measurable {n : ℕ} (a : Fin n → ℝ) : MeasurableSet (cell a) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)

theorem cell_measure {n : ℕ} (a : Fin n → ℝ) :
    (volume : Measure (Fin n → ℝ)).restrict (cell a)=
      Measure.pi (fun i ↦ (volume : Measure ℝ).restrict (Ioc (a i) (a i+1))) :=
  Measure.restrict_pi_pi _ _

theorem quotient_cell_measurePreserving {n : ℕ} (a : Fin n → ℝ) :
    MeasurePreserving (quotientMap n) (volume.restrict (cell a)) (haar n) := by
  rw [cell_measure]
  apply measurePreserving_pi
  intro i
  have h := AddCircle.measurePreserving_mk (1 : ℝ) (a i)
  simpa only [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using h

variable {F : Type*} [NormedAddCommGroup F]

def lift {n : ℕ} (f : Torus n → F) : (Fin n → ℝ) → F := f ∘ quotientMap n

theorem lift_memLp_cell {n : ℕ} {p : ℝ≥0∞} {f : Torus n → F}
    (hf : MemLp f p (haar n)) (a : Fin n → ℝ) :
    MemLp (lift f) p (volume.restrict (cell a)) :=
  hf.comp_measurePreserving (quotient_cell_measurePreserving a)

theorem lift_eLpNorm_cell {n : ℕ} {p : ℝ≥0∞} {f : Torus n → F}
    (hf : AEStronglyMeasurable f (haar n)) (a : Fin n → ℝ) :
    eLpNorm (lift f) p (volume.restrict (cell a))=eLpNorm f p (haar n) :=
  eLpNorm_comp_measurePreserving hf (quotient_cell_measurePreserving a)

omit [NormedAddCommGroup F] in
theorem lift_int_periodic {n : ℕ} (f : Torus n → F) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    lift f (x+fun i ↦ (k i : ℝ))=lift f x := by
  apply congrArg f
  ext i
  change ((x i+(k i : ℝ) : ℝ) : AddCircle (1 : ℝ))=(x i : AddCircle (1 : ℝ))
  rw [AddCircle.coe_add,show (k i : ℝ)=k i • (1 : ℝ) by simp,
    AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,add_zero]

end ANNS.TorusL2
