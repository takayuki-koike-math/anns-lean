module

public import Oka.FlatFamilyVanishing

/-! Numerical and sheaf-theoretic vanishing in a whole range agree, including the largest nonvanishing degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
include a b hf hM hc hr

theorem vanish_range (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    (∀ i ≥ q, h u M c b i p = 0) ↔
      ∀ i ≥ q, p ∉ moduleSupport (Parameter.image u M i) := by
  refine ⟨fun t i hi => (vanish u c d a b hf hM hc hr i p k (t i hi)).1,fun r i hi => ?_⟩
  apply (zero_iff u c d a b hf hM hc hr i p k).mpr
  exact ⟨r i hi,of_free u c d a b hf hM hr p k i
    (fun j hj => ⟨0,LocalRank.free_zero _ _ (r j (by omega))⟩)⟩

theorem highest (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    IsGreatest {i | 0 < h u M c b i p} q ↔
      IsGreatest {i | p ∈ moduleSupport (Parameter.image u M i)} q := by
  have e := vanish_range u c d a b hf hM hc hr p k (q+1)
  constructor
  · rintro ⟨m,t⟩
    have z : ∀ i ≥ q+1, h u M c b i p = 0 := fun i hi =>
      Nat.eq_zero_of_not_pos fun a => (not_le_of_gt hi) (t a)
    refine ⟨?_,fun i hi => le_of_not_gt fun w => e.mp z i w hi⟩
    have r := (tail_onto u c d a b hf hM hr p k q).mp
      (zero_above u c d a b hf hM hc hr q p k z) q le_rfl
    exact by_contra fun n => (Nat.ne_of_gt m) ((zero_iff u c d a b hf hM hc hr q p k).mpr ⟨n,r⟩)
  · rintro ⟨m,t⟩
    have z : ∀ i ≥ q+1, p ∉ moduleSupport (Parameter.image u M i) := fun i hi a =>
      (not_le_of_gt hi) (t a)
    exact ⟨Nat.pos_of_ne_zero fun n => (vanish u c d a b hf hM hc hr q p k n).1 m,
      fun i hi => le_of_not_gt fun w => (Nat.ne_of_gt hi) (e.mpr z i w)⟩
end Oka.Grauert.FlatFamily
