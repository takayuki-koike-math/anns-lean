module

public import Oka.AnalyticSetsRadical
public import Oka.SaturationCountable

/-! Finite jets test the saturation of any ideal. Discrete jets test membership in every countably generated ideal. -/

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

def Jets (E : Set Y) : Prop :=
  ∀ n : E → ℕ, ∃ z ∈ I, ∀ y : E, global S y.val z - global S y.val g ∈ maximal D y.val ^ n y

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem jets_iff : Jets D I g E ↔
    Saturation.Approximable (M := SheafOfModules.unit S) D c I g E := by
  have e (n : E → ℕ) (z : Coeff S ⊤) :
      (∀ y : E, global S y.val z - global S y.val g ∈ maximal D y.val ^ n y) ↔
        Saturation.Agrees (M := SheafOfModules.unit S) D c g z E n := by
    apply forall_congr'
    intro y
    rw [← unitEquiv_power D c,map_sub,unitEquiv_global,unitEquiv_global]
  constructor
  · intro h n
    obtain ⟨z,hz,t⟩ := h n
    exact ⟨z,hz,(e n z).mp t⟩
  intro h n
  obtain ⟨z,hz,t⟩ := h n
  exact ⟨z,hz,(e n z).mpr t⟩

include b c H hs

theorem finite_jets :
    (∀ E : Set Y, E.Finite → Jets D I g E) ↔ g ∈ sat I := by
  simp_rw [jets_iff D c]
  exact Saturation.finite_iff (M := SheafOfModules.unit S) D c I g b hs H hs

theorem radical_jets :
    let _ := Adic.ring D
    (∀ E : Set Y, E.Finite → Jets D I.radical g E) ↔ g ∈ zeroIdeal D (zeros D I) := by
  let _ := Adic.ring D
  refine (finite_jets D b c I.radical g hs H).trans ?_
  rw [show sat I.radical = zeroIdeal D (zeros D I) from nullstellensatz D b c I hs H]

theorem discrete_jets (q : Saturation.CountablyGenerated (M := SheafOfModules.unit S) I) :
    (∀ E : Set Y, Remmert.Isolated E → Jets D I g E) ↔ g ∈ I := by
  simp_rw [jets_iff D c]
  exact Saturation.countable (M := SheafOfModules.unit S) D c I g b hs H hs q

theorem interpolate (d : Remmert.Isolated E) (n : E → ℕ)
    (v : ∀ y : E, stalk S y.val) (h : ∀ y : E, v y ∈ ext I y.val) :
    ∃ s ∈ sat I, ∀ y : E, global S y.val s - v y ∈ maximal D y.val ^ n y := by
  obtain ⟨s,k,t⟩ := Saturation.interpolate (M := SheafOfModules.unit S) D c I b H hs d n
    (fun y => unitEquiv c y.val (v y)) (fun y => (module_iff c I _ _).mp (h y))
  refine ⟨s,k,fun y => (unitEquiv_power D c _ _).mp ?_⟩
  rw [map_sub,unitEquiv_global]
  exact t y
end Oka.Grauert.AnalyticSets
