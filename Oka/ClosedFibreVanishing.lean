module

public import Oka.ClosedFibreEuler
public import Oka.TraceFamilySupport

/-! The highest nonvanishing degree can be read off before or after specializing to the closed fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S)) (hD : ∀ V, Function.Injective (D.map V))

include a b hf hM hc

omit [SecondCountableTopology Y] in
theorem dim_zero (q : ℕ) (p : Y) :
    h u M c d q p = 0 ↔ Subsingleton (H u M c d q p) := by
  let _ := Isolated.finite_closed u q c p d a b hf hM hc
  exact Module.finrank_zero_iff

include hr

theorem vanishing (q : ℕ) (p : Y) (k : FlatAlong u M p d) :
    Subsingleton (H u M c d q p) ↔
      Subsingleton (target f p M q) ∧ TraceChange.Good u q p d M := by
  rw [← dim_zero u c d a b hf hM hc q p,dimensions u c d a b hf,
    TraceFamily.zero_iff u q c p a b hf hM,← TraceBase.good u q c p d a b hf]
  exact FlatFamily.zero_iff u c d a b hf hM hc hr q p k

theorem tail (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    (∀ i ≥ q, Subsingleton (H u M c d i p)) ↔ ∀ i ≥ q, Subsingleton (target f p M i) := by
  simp only [← dim_zero u c d a b hf hM hc,
    TraceFamily.zero_iff u _ c p a b hf hM]
  rw [dimensions u c d a b hf]
  exact FlatFamily.vanish_range u c d a b hf hM hc hr p k q

theorem highest (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    IsGreatest {i | Nontrivial (H u M c d i p)} q ↔
      IsGreatest {i | Nontrivial (target f p M i)} q := by
  simp only [← not_subsingleton_iff_nontrivial,← dim_zero u c d a b hf hM hc,
    TraceFamily.zero_iff u _ c p a b hf hM,not_not,← Nat.pos_iff_ne_zero]
  rw [dimensions u c d a b hf]
  exact FlatFamily.highest u c d a b hf hM hc hr p k q
end Oka.Grauert.ClosedFibre
