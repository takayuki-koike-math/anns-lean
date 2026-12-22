module

public import ANNSUedaBridge.DivergentFormal
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # ANNS IV.6.4–5. A divergent formal automorphism at the point center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace LinearTube.PowerGerm

/-- The series in IV.6.4, including its constant term. -/
def factorialSeries : PowerSeries ℂ := PowerSeries.mk factorial

theorem coeff_factorialSeries (n : ℕ) :
    PowerSeries.coeff n factorialSeries = (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n factorial

theorem constant_factorialSeries : PowerSeries.constantCoeff factorialSeries = 1 := by
  simp [factorialSeries,PowerSeries.constantCoeff_mk,factorial]

theorem isUnit_factorialSeries : IsUnit factorialSeries := by
  rw [PowerSeries.isUnit_iff_constantCoeff,constant_factorialSeries]
  exact isUnit_one

def factorialUnit : (PowerSeries ℂ)ˣ := isUnit_factorialSeries.unit

theorem factorialUnit_coeff (n : ℕ) :
    PowerSeries.coeff n factorialUnit.val = (n.factorial : ℂ) :=
  coeff_factorialSeries n

variable {m : ℕ} (hm : 0 < m)

/-- Power series associated to the germ on shrinking discs. -/
def seriesOf (f : O hm) : PowerSeries ℂ := PowerSeries.mk (formal hm f)

theorem seriesOf_injective : Injective (seriesOf hm) := by
  intro f g h
  apply injective hm
  funext n
  simpa only [seriesOf,PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h

theorem example_6_4 : factorialUnit.val ∉ range (seriesOf hm) := by
  rintro ⟨f,e⟩
  apply factorial_not_mem hm
  refine ⟨f,?_⟩
  funext n
  simpa only [seriesOf,PowerSeries.coeff_mk,factorialUnit_coeff,factorial] using
    congrArg (PowerSeries.coeff n) e

end LinearTube.PowerGerm
end
end ANNS.ChapterIV.JetTopology
