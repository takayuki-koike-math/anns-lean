module

public import Oka.AnalyticSetsIdeal

/-! The zero locus of an arbitrary global ideal is analytic. Passing to saturation or to the radical does not change it. -/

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

theorem in_zeros (p : Y) : p ∈ zeros D I ↔ ∀ g ∈ I, Parameter.value D g p = 0 :=
  ⟨fun h g hg => h ⟨g,hg⟩,fun h j => h j.val j.property⟩

theorem le_vanishing : I ≤ zeroIdeal D (zeros D I) :=
  fun g hg p hp => (in_zeros D I p).mp hp g hg

theorem zero_sat : sat (zeroIdeal D Z) = zeroIdeal D Z := by
  let K := vanishing D Z
  have e : zeroIdeal D Z = (show Ideal (Coeff S ⊤) from Saturation.values K) := by
    ext g
    exact ⟨fun h y hy => h y.val hy,fun h y hy => h (⟨y,trivial⟩ : (⊤ : Opens Y)) hy⟩
  rw [e]
  exact Saturation.saturated_values K

theorem radical_le :
    let _ := Adic.ring D
    I.radical ≤ zeroIdeal D (zeros D I) := by
  let _ := Adic.ring D
  dsimp only
  intro s hs y hy
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hs
  have h := (in_zeros D I y).mp hy _ hn
  unfold Parameter.value Functions.val at h ⊢
  rw [map_pow,map_pow] at h
  exact eq_zero_of_pow_eq_zero h

theorem zeros_radical :
    let _ := Adic.ring D
    zeros D I.radical = zeros D I := by
  let _ := Adic.ring D
  ext y
  exact ⟨fun h => (in_zeros D I y).mpr (fun g hg =>
    (in_zeros D I.radical y).mp h g (Ideal.le_radical hg)),
    fun h => (in_zeros D I.radical y).mpr (fun g hg => radical_le D I hg y h)⟩

variable (hs : Coherent S (SheafOfModules.unit S))
include c b hs in
theorem zeros_sat : zeros D (sat I) = zeros D I := by
  ext y
  rw [zeros_iff,ext_sat D b c I hs,zeros_iff]

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
include b in
theorem analytic : AnalyticSubset B (zeros D I) := analytic_zero D b (family I)
end Oka.Grauert.AnalyticSets
