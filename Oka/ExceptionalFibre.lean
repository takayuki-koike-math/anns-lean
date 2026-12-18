module

public import Oka.ExceptionalStable
public import Oka.ExceptionalTop

/-! Apply formal reconstruction to exactly those fibres whose intersection with the support is infinite. In positive degrees no omitted fibre contributes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {E : Set Y} {p : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E)

abbrev bad (f : TopCat.of X ⟶ TopCat.of Y) (M : SheafOfModules.{0} R) :=
  Leray.exceptional f (moduleSupport M)

include a b hf

theorem support (hM : Coherent R M) (hq : 0 < q) :
    moduleSupport (Parameter.image u M q) ⊆ bad f M :=
  fun p hp e => SupportedFibres.vanishing u M p a b hf e q hq M Subset.rfl hM hp

include H hM hc

theorem two_orders (he : (bad f M).Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∃ m : ℕ, ∀ k ≥ m, ∀ j : ℕ, 0 < j →
      Computes u j c a b M (bad f M) k n :=
  simultaneous u c a b H hf hM hc (fun j => support u j a b hf hM) he

theorem one_order (he : (bad f M).Finite) (hq : 0 < q)
    (ht : Leray.BoundedBy R (moduleSupport M) q) {n : ℕ} (hn : hdim u q c M ≤ n) :
    Function.Bijective (stages u q c a b M (bad f M) n) :=
  top_order u q c a b H hf hM hc (support u q a b hf hM hq) he
    (fun p => (Leray.dimension_iff q u a b H hf).mp ht p.val) hn

theorem sum_formula (he : (bad f M).Finite) (hq : 0 < q) :
    let _ := he.fintype
    hdim u q c M = ∑ p : bad f M, length u q c M p.val :=
  dimension u q c a b H hf hM hc (support u q a b hf hM hq) he

def formal (a : Atlas A) (b : Atlas B) (H : IsStein B) (hf : ProperSupport f M)
    (hM : Coherent R M) (hc : (D.map ⊤).comp c = b.scalars)
    (d : _root_.IsDiscrete (bad f M)) (hq : 0 < q) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q ≃ₗ[ℂ] ((p : bad f M) → LocalAdic.pointSystem u M q c p.val b) :=
  reconstruct u q c a b H hf hM hc (support u q a b hf hM hq)
    (Leray.isolated_of (SupportedFibres.analytic_on_support g T a b hf hM).closed d)
end Oka.Grauert.Exceptional
