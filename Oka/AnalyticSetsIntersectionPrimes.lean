module

public import Oka.AnalyticSetsMinimal

/-! The full vanishing ideal is the irredundant intersection of component primes, even for infinitely many components. -/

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

theorem vanishing_union (G : Set (Set Y)) :
    zeroIdeal D (⋃₀ G) = ⨅ Z : G, zeroIdeal D Z.val := by
  ext g
  rw [Ideal.mem_iInf]
  constructor
  · exact fun h Z y hy => h y (mem_sUnion.mpr ⟨Z,Z.property,hy⟩)
  rintro h y ⟨Z,hZ,k⟩
  exact h ⟨Z,hZ⟩ y k

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hs : Coherent S (SheafOfModules.unit S))
variable (H : IsStein B)
include b

theorem intersection (a : AnalyticSubset B E) :
    zeroIdeal D E = ⨅ Z : components B E, zeroIdeal D Z.val :=
  (congrArg (zeroIdeal D) (cover b a)).symm.trans (vanishing_union D _)

include c hs H

theorem irredundant (a : AnalyticSubset B E) (h : Z ∈ components B E) :
    zeroIdeal D E < ⨅ L : ↥(components B E \ {Z}), zeroIdeal D L.val := by
  rw [← vanishing_union]
  have i : (components B E \ {Z}) ⊆ components B E := sdiff_subset
  refine lt_of_le_not_ge (anti D ((sUnion_mono i).trans (cover b a).le)) ?_
  intro t
  have k := (galois D _).mpr t
  rw [zeros_zeroIdeal D b c hs H (subfamily b a i)] at k
  exact omitted b a h i (fun u => u.2 rfl) (h.1.2.2.trans k)

theorem intersection_minimal :
    let _ := Adic.ring D
    sat I.radical = sInf {J | J ∈ I.minimalPrimes ∧ (zeros D J).Nonempty} := by
  let _ := Adic.ring D
  refine (nullstellensatz D b c I hs H).trans (le_antisymm (le_sInf ?_) ?_)
  · intro J h
    exact (anti D (opposite D h.1.1.2)).trans (prime D b c J hs H h.1.1.1 h.2).ge
  rw [intersection D b (analytic D b I)]
  apply le_iInf
  intro Z
  apply sInf_le
  exact ⟨minimal D b c I hs H Z.property,
    Z.property.1.2.1.1.mono ((galois D _).mpr le_rfl)⟩
end Oka.Grauert.AnalyticSets
