module

public import Oka.AnalyticSetsWeak

/-! A primary ideal with a common zero is recovered from that one stalk. Its algebraic radical is the full vanishing ideal. -/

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

variable (h : let _ := Adic.ring D; I.IsPrimary)
include b c H hs h

theorem primary (hp : p ∈ zeros D I) : g ∈ I ↔ global S p g ∈ ext I p := by
  let _ := Adic.ring D
  refine ⟨fun k => Ideal.mem_map_of_mem _ k,fun k => ?_⟩
  obtain ⟨r,hr,t⟩ := (denominator D b c I g hs H p).mp k
  rw [mul_comm] at t
  exact ((Ideal.isPrimary_iff.mp h).2 t).resolve_right fun e =>
    one_ne_zero (hr.symm.trans (radical_le D I e p hp))

theorem primary_sat (k : (zeros D I).Nonempty) : sat I = I := by
  obtain ⟨p,hp⟩ := k
  refine le_antisymm (fun g hg => ?_) (le_sat I)
  exact (primary D b c I g hs H h hp).mpr ((mem_sat D b c I g hs).mp hg p)

theorem primary_iff : sat I = I ↔ (zeros D I).Nonempty := by
  let _ := Adic.ring D
  refine ⟨fun e => ?_,primary_sat D b c I hs H h⟩
  exact ne_empty_iff_nonempty.mp fun k =>
    (Ideal.isPrimary_iff.mp h).1 (e.symm.trans ((weak D b c I hs).mpr k))

theorem primary_radical (k : (zeros D I).Nonempty) :
    let _ := Adic.ring D
    I.radical = zeroIdeal D (zeros D I) := by
  let _ := Adic.ring D
  have t : (zeros D I.radical).Nonempty :=
    (show zeros D I.radical = zeros D I from zeros_radical D I).symm ▸ k
  exact (primary_sat D b c I.radical hs H (Ideal.isPrime_radical h).isPrimary t).symm.trans
    (nullstellensatz D b c I hs H)

omit h in
theorem prime (r : I.IsPrime) (k : (zeros D I).Nonempty) :
    I = zeroIdeal D (zeros D I) := by
  let _ := Adic.ring D
  exact r.isRadical.radical.symm.trans (primary_radical D b c I hs H r.isPrimary k)
end Oka.Grauert.AnalyticSets
