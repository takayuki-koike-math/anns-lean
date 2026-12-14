module

public import ANNS.ChapterI.TorusLocalLp

/-! # A measurable, measure-preserving section of the torus fundamental cell

The section is the product of mathlib's actual `AddCircle.equivIoc` maps.
It sends normalized Haar measure to Lebesgue measure on the half-open unit
cube, so arbitrary locally Lp data can be restricted and descended there.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology
open scoped ENNReal

namespace ANNS.TorusL2
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def cellSection {n : ℕ} (a : Fin n → ℝ) (t : Torus n) : Fin n → ℝ :=
  fun i ↦ (AddCircle.equivIoc (1 : ℝ) (a i) (t i)).val

theorem cellSection_mem {n : ℕ} (a : Fin n → ℝ) (t : Torus n) :
    cellSection a t ∈ cell a := by
  intro i _
  exact (AddCircle.equivIoc (1 : ℝ) (a i) (t i)).property

theorem quotient_cellSection {n : ℕ} (a : Fin n → ℝ) (t : Torus n) :
    quotientMap n (cellSection a t)=t := by
  ext i
  exact AddCircle.coe_equivIoc

theorem cellSection_quotient {n : ℕ} {a x : Fin n → ℝ} (hx : x ∈ cell a) :
    cellSection a (quotientMap n x)=x := by
  ext i
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (hx i (mem_univ i)))

theorem cellSection_measurePreserving {n : ℕ} (a : Fin n → ℝ) :
    MeasurePreserving (cellSection a) (haar n) (volume.restrict (cell a)) := by
  rw [cell_measure]
  apply measurePreserving_pi
  intro i
  have h := (measurePreserving_subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := a i))
  simpa only [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using! h

theorem cellSection_measurable {n : ℕ} (a : Fin n → ℝ) : Measurable (cellSection a) :=
  (cellSection_measurePreserving a).measurable

theorem memLp_cell_of_local {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : (Fin n → ℝ) → F} (hf : LocalLp.On f p volume univ)
    (a : Fin n → ℝ) : MemLp f p (volume.restrict (cell a)) := by
  have hK : IsCompact (Set.univ.pi (fun i ↦ Icc (a i) (a i+1))) :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  apply (hf.memLp_compact (Set.subset_univ _) hK).mono_measure
  apply Measure.restrict_mono_set
  intro x hx i hi
  exact ⟨(hx i hi).1.le,(hx i hi).2⟩

theorem descend_memLp {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} {f : (Fin n → ℝ) → F} (hf : LocalLp.On f p volume univ)
    (a : Fin n → ℝ) : MemLp (f ∘ cellSection a) p (haar n) :=
  (memLp_cell_of_local hf a).comp_measurePreserving (cellSection_measurePreserving a)

end ANNS.TorusL2
