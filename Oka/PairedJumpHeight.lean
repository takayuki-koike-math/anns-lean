module

public import Oka.PairedJumpCohomology

/-! The index in the relative filtration is at most either parity sum. One weighted test works when no two consecutive weights vanish. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PairedJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan _root_.Oka.Grauert.Perfect DimensionVector RegularSequence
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

include a b hf hM hc flat hr

theorem strict_near (w : ℕ → ℕ) (hw : ∀ i, 0 < adjacent w i) (p : Y) :
    ∀ᶠ y in 𝓝 p, values u M c d y ≠ values u M c d p →
      count u M c d w y < count u M c d w p :=
  (paired u c d a b hf hM hc flat hr p).mono fun _ r k =>
    r.strict (DimensionVector.finite u c d a b hf hM hc flat p).choose_spec k w hw

theorem height (w : ℕ → ℕ) (hw : ∀ i, 0 < adjacent w i)
    {p : Y} {n : ℕ} (hp : p ∈ FibreLevels.levels u M c d E n) :
    n ≤ count u M c d w p :=
  FibreLevels.height (strict_near u c d a b hf hM hc flat hr w hw) hp

theorem parity_bound {p : Y} {n : ℕ} (hp : p ∈ FibreLevels.levels u M c d E n) :
    n ≤ min (count u M c d even p) (count u M c d odd p) :=
  le_min (height u c d a b hf hM hc flat hr even
    (by rw [adjacent_even]; exact fun _ => Nat.one_pos) hp)
    (height u c d a b hf hM hc flat hr odd
      (by rw [adjacent_odd]; exact fun _ => Nat.one_pos) hp)

theorem twice {p : Y} {n : ℕ} (hp : p ∈ FibreLevels.levels u M c d E n) :
    2 * n ≤ total u M c d p := by
  have l := le_min_iff.mp (parity_bound u c d a b hf hM hc flat hr hp)
  rw [total_eq,count,sum_parity (DimensionVector.finite u c d a b hf hM hc flat p).choose_spec,
    two_mul]
  exact Nat.add_le_add l.1 l.2

theorem minimum (w : ℕ → ℕ) (hw : ∀ i, 0 < adjacent w i) (p : Y) :
    (∀ᶠ y in 𝓝 p, count u M c d w p ≤ count u M c d w y) ↔
      ∀ᶠ y in 𝓝 p, ∀ i, ClosedFibre.h u M c d i y = ClosedFibre.h u M c d i p := by
  refine ⟨fun s => ?_,fun s => ?_⟩
  · filter_upwards [strict_near u c d a b hf hM hc flat hr w hw p,s] with y t k
    exact fun i => congrFun (by_contra fun ne => (t ne).not_ge k : values u M c d y =
      values u M c d p) i
  exact s.mono fun y t => (congrArg (weighted w)
    (show values u M c d y = values u M c d p from funext t)).ge

include hD in
theorem all_degrees (w : ℕ → ℕ) (hw : ∀ i, 0 < adjacent w i) (p : Y) :
    (∀ᶠ y in 𝓝 p, count u M c d w p ≤ count u M c d w y) ↔
      p ∉ ImageRank.singular u M :=
  (minimum u c d a b hf hM hc flat hr w hw p).trans
    (ClosedFibre.simultaneous u c d a b hf hM hc flat hr hD p)
end Oka.Grauert.PairedJump
