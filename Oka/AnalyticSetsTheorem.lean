module

public import Oka.AnalyticSetsDenominator

/-! The global Nullstellensatz for arbitrary ideals on a Stein space: the saturation of the algebraic radical is precisely the full vanishing ideal. -/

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

include b c hs

theorem germ_vanishes (h : g ∈ zeroIdeal D (zeros D I)) (p : Y) :
    let _ := StalkRing.ring D p
    global S p g ∈ (ext I p).radical := by
  let _ := StalkRing.ring D p
  rw [ext_eq]
  apply (radical_iff D b c hs (show p ∈ (⊤ : Opens Y) from trivial) (family I) g).mpr
  exact Eventually.of_forall (fun y _ hy => h y hy)

include H

theorem ext_radical_global (p : Y) :
    let _ := Adic.ring D
    let _ := StalkRing.ring D p
    global S p g ∈ ext I.radical p ↔ global S p g ∈ (ext I p).radical := by
  let _ := Adic.ring D
  exact (denominator D b c I.radical g hs H p).trans
    (radical_denominator D b c I g hs H p).symm

theorem nullstellensatz :
    let _ := Adic.ring D
    sat I.radical = zeroIdeal D (zeros D I) := by
  let _ := Adic.ring D
  apply le_antisymm
  · exact (Saturation.monotone (M := SheafOfModules.unit S) (radical_le D I)).trans
      (zero_sat D).le
  intro g h
  apply (mem_sat D b c I.radical g hs).mpr
  exact fun p => (ext_radical_global D b c I g hs H p).mpr (germ_vanishes D b c I g hs h p)

theorem fixed_ideal :
    let _ := Adic.ring D
    I = zeroIdeal D (zeros D I) ↔ I.IsRadical ∧ sat I = I := by
  let _ := Adic.ring D
  rw [← show sat I.radical = zeroIdeal D (zeros D I) from nullstellensatz D b c I hs H]
  constructor
  · intro h
    have e : I.radical = I := le_antisymm ((le_sat I.radical).trans h.ge) Ideal.le_radical
    rw [e] at h
    exact ⟨fun _ k => e.le k,h.symm⟩
  rintro ⟨h,k⟩
  rw [h.radical,k]
end Oka.Grauert.AnalyticSets
