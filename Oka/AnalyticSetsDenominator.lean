module

public import Oka.AnalyticSetsZeros

/-! Clearing one denominator at a point for arbitrary global ideals and for their radicals on a Stein space. -/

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

include b c H hs D

theorem denominator (p : Y) :
    global S p g ∈ ext I p ↔ ∃ r : Coeff S ⊤, Parameter.value D r p = 1 ∧ r * g ∈ I := by
  rw [module_global c]
  exact Saturation.denominator D c (M := SheafOfModules.unit S) I g b H hs hs p

theorem radical_denominator (p : Y) :
    let _ := Adic.ring D
    let _ := StalkRing.ring D p
    global S p g ∈ (ext I p).radical ↔
      ∃ r : Coeff S ⊤, Parameter.value D r p = 1 ∧ r * g ∈ I.radical := by
  let _ := Adic.ring D
  let _ := StalkRing.ring D p
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp h
    rw [← map_pow] at hn
    obtain ⟨r,hr,k⟩ := (denominator D b c I _ hs H p).mp hn
    refine ⟨r,hr,Ideal.mem_radical_iff.mpr ⟨n+1,?_⟩⟩
    rw [mul_pow,pow_succ,pow_succ g,← mul_assoc,mul_assoc (r^n)]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ k)
  rintro ⟨r,hr,k⟩
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp k
  have e := Ideal.mem_map_of_mem (global S p) hn
  rw [map_pow,map_mul] at e
  exact ((ext I p).radical.unit_mul_mem_iff_mem
    ((StalkRing.unit_iff D b _).mpr (by rw [eval_global,hr]; exact one_ne_zero))).mp
    (Ideal.mem_radical_iff.mpr ⟨n,e⟩)
end Oka.Grauert.AnalyticSets
