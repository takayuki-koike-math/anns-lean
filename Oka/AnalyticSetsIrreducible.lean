module

public import Oka.AnalyticSetsPrimary

/-! Analytic irreducibility and prime ideals with a common zero, including the order correspondence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}
variable (I J : Ideal (Coeff S ⊤)) (g : Coeff S ⊤)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hs : Coherent S (SheafOfModules.unit S))
variable (H : IsStein B)

def Irreducible (B : Functions Y) (E : Set Y) : Prop :=
  E.Nonempty ∧ ∀ Z L : Set Y, AnalyticSubset B Z → AnalyticSubset B L →
    E ⊆ Z ∪ L → E ⊆ Z ∨ E ⊆ L

include b c hs H

theorem prime_iff : (zeroIdeal D E).IsPrime ↔ Irreducible B E := by
  let _ := Adic.ring D
  constructor
  · intro h
    refine ⟨ne_empty_iff_nonempty.mp (fun k => h.ne_top ((top_iff D).mpr k)),?_⟩
    intro Z L a t i
    have u : zeroIdeal D Z * zeroIdeal D L ≤ zeroIdeal D E := by
      rw [← galois,zeros_mul,zeros_zeroIdeal D b c hs H a,zeros_zeroIdeal D b c hs H t]
      exact i
    have e := h.mul_le.mp u
    rwa [← galois,← galois,zeros_zeroIdeal D b c hs H a,zeros_zeroIdeal D b c hs H t] at e
  intro h
  refine ⟨fun k => (ne_empty_iff_nonempty.mpr h.1) ((top_iff D).mp k),?_⟩
  intro g r m
  let Z (a : Coeff S ⊤) := zeroSet D (fun _ : Unit => a)
  have i : E ⊆ Z g ∪ Z r := by
    intro y hy
    have e := m y hy
    unfold Parameter.value Functions.val at e
    rw [map_mul,map_mul,mul_eq_zero] at e
    exact e.imp (fun a _ => a) (fun a _ => a)
  exact (h.2 _ _ (Nullstellensatz.analytic D _) (Nullstellensatz.analytic D _) i).imp
    (fun e y hy => e hy ()) (fun e y hy => e hy ())

def primes :
    {E : Set Y // AnalyticSubset B E ∧ Irreducible B E} ≃o
      OrderDual {I : Ideal (Coeff S ⊤) // I.IsPrime ∧ (zeros D I).Nonempty} where
  toFun E := OrderDual.toDual ⟨zeroIdeal D E.val,(prime_iff D b c hs H).mpr E.property.2,
    by rw [zeros_zeroIdeal D b c hs H E.property.1]; exact E.property.2.1⟩
  invFun I := ⟨zeros D (OrderDual.ofDual I).val,analytic D b _,by
    obtain ⟨I,k,t⟩ := OrderDual.ofDual I
    exact (prime_iff D b c hs H).mp ((prime D b c I hs H k t) ▸ k)⟩
  left_inv E := Subtype.ext (zeros_zeroIdeal D b c hs H E.property.1)
  right_inv I := Subtype.ext (prime D b c _ hs H (OrderDual.ofDual I).property.1
    (OrderDual.ofDual I).property.2).symm
  map_rel_iff' := by
    intro E Z
    change zeroIdeal D Z.val ≤ zeroIdeal D E.val ↔ E.val ⊆ Z.val
    rw [← galois,zeros_zeroIdeal D b c hs H Z.property.1]
end Oka.Grauert.AnalyticSets
