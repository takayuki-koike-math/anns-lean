module

public import Oka.FormalLiftsGlobal
public import Oka.LocalEstimates
public import Oka.JetInterpolationDiscrete

/-! Equality on a sufficiently high infinitesimal fibre forces any fixed jet equality, uniformly over the cohomological degree. The reverse implication works at the same order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)

variable [T2Space X] [T2Space Y] (a : Atlas A) (b : Atlas B)

theorem from_power (x z : (under M).H q) (n : ℕ)
    (h : Exceptional.sectionGerm u q c M p z - Exceptional.sectionGerm u q c M p x ∈
      JetInterpolation.power D c (Parameter.image u M q) p n) :
    FormalLifts.restrict u q c p a b M n z = FormalLifts.restrict u q c p a b M n x := by
  have e := LinearMap.mem_ker.mp (filtration_le u M q c p _ a (coordinates_closed D b p) n h)
  rw [map_sub,sub_eq_zero] at e
  exact e

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)

include hf hM in
theorem into_power (n : ℕ) :
    ∃ k : ℕ, ∀ q : ℕ, ∀ x z : (under M).H q,
      FormalLifts.restrict u q c p a b M k z = FormalLifts.restrict u q c p a b M k x →
        Exceptional.sectionGerm u q c M p z - Exceptional.sectionGerm u q c M p x ∈
          JetInterpolation.power D c (Parameter.image u M q) p n := by
  obtain ⟨r,h⟩ := estimates u M c p _ a (coordinates_closed D b p) b hf hM n
  refine ⟨r+n,fun q x z e => (h r le_rfl q).1 (LinearMap.mem_ker.mpr ?_)⟩
  rw [map_sub,sub_eq_zero]
  exact e
end Oka.Grauert.Saturation
