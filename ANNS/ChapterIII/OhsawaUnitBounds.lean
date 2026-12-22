module

public import ANNS.ChapterIII.OhsawaCountableControl

/-! # ANNS III.2.196. Uniform bounds on a common zero neighbourhood. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2110000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {U V : Type}
variable [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]

def UnitBounds (L : V → U →L[ℂ] ℂ) (x y : ℕ → V) : Prop :=
  ∀ᶠ z in 𝓝 (0 : U), ∀ i, ‖L (x i) z‖ ≤ 1 ∧ ‖L (y i) z‖ ≤ 1

theorem unit_near_zero (f : U →L[ℂ] ℂ) : ∀ᶠ z in 𝓝 0, ‖f z‖ ≤ 1 :=
  (f.continuous.norm.continuousAt.eventually (ge_mem_nhds (by simp : ‖f 0‖ < 1)))

theorem control_units [FirstCountableTopology U] (L : V → U →L[ℂ] ℂ) :
    CountableControl (UnitBounds L) := by
  obtain ⟨W,h⟩ := (𝓝 (0 : U)).exists_antitone_basis
  let B (m : ℕ) := {v : V | ∀ z ∈ W m, ‖L v z‖ ≤ 1}
  refine ⟨fun _ => B,?_,?_⟩
  · intro _ x
    exact h.mem_iff.mp (unit_near_zero (L x))
  · intro x y d
    obtain ⟨m,e⟩ := d 0
    obtain ⟨N,t⟩ := eventually_atTop.1 e
    have r : ∀ᶠ z in 𝓝 (0 : U), ∀ i ∈ Iio N, ‖L (x i) z‖ ≤ 1 ∧ ‖L (y i) z‖ ≤ 1 :=
      (eventually_all_finite (finite_Iio N)).mpr
        fun i _ => (unit_near_zero (L (x i))).and (unit_near_zero (L (y i)))
    have a : W m ∈ 𝓝 (0 : U) := h.mem_iff.mpr ⟨m,Subset.rfl⟩
    filter_upwards [r,a] with z hz hw
    intro i
    rcases lt_or_ge i N with hi|hi
    · exact hz i hi
    · exact ⟨(t i hi).1 z hw,(t i hi).2 z hw⟩

end ANNS.ChapterIII.Ohsawa.ClosedRange
