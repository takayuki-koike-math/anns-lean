module

public import Oka.AnalyticSetsDense

/-! Over a Stein space the components of the zero locus of an arbitrary ideal are exactly the minimal primes with a common zero. -/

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

include b c H hs

theorem prime_set (t : J.IsPrime) (k : (zeros D J).Nonempty) : Irreducible B (zeros D J) :=
  (prime_iff D b c hs H).mp (by
    have h := prime D b c J hs H t k
    exact h ▸ t)

theorem minimal (h : E ∈ components B (zeros D I)) :
    let _ := Adic.ring D
    zeroIdeal D E ∈ I.minimalPrimes := by
  let _ := Adic.ring D
  refine ⟨⟨(prime_iff D b c hs H).mpr h.1.2.1,(galois D _).mp h.1.2.2⟩,?_⟩
  intro J t i
  have k : E ⊆ zeros D J := (galois D _).mpr i
  have u := h.1.2.1.1.mono k
  have j : zeros D J ⊆ E := h.2
    ⟨analytic D b J,prime_set D b c J hs H t.1 u,opposite D t.2⟩ k
  exact (anti D j).trans (prime D b c J hs H t.1 u).ge

theorem of_minimal (h : let _ := Adic.ring D; J ∈ I.minimalPrimes)
    (k : (zeros D J).Nonempty) :
    zeros D J ∈ components B (zeros D I) := by
  let _ := Adic.ring D
  refine ⟨⟨analytic D b J,prime_set D b c J hs H h.1.1 k,opposite D h.1.2⟩,?_⟩
  intro Z t i
  apply (galois D J).mpr
  exact h.2 ⟨(prime_iff D b c hs H).mpr t.2.1,(galois D I).mp t.2.2⟩
    ((anti D i).trans (prime D b c J hs H h.1.1 k).ge)

def minimalEquiv :
    let _ := Adic.ring D
    components B (zeros D I) ≃
      {J : Ideal (Coeff S ⊤) // J ∈ I.minimalPrimes ∧ (zeros D J).Nonempty} := by
  let _ := Adic.ring D
  exact {
    toFun Z := ⟨zeroIdeal D Z.val,minimal D b c I hs H Z.property,
      by rw [zeros_zeroIdeal D b c hs H Z.property.1.1]; exact Z.property.1.2.1.1⟩
    invFun J := ⟨zeros D J.val,of_minimal D b c I J.val hs H J.property.1 J.property.2⟩
    left_inv Z := Subtype.ext (zeros_zeroIdeal D b c hs H Z.property.1.1)
    right_inv J := Subtype.ext (prime D b c J.val hs H J.property.1.1.1 J.property.2).symm
  }
end Oka.Grauert.AnalyticSets
