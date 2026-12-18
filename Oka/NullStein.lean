module

public import Oka.NullCompact
public import Oka.AtlasCoherence

/-! The global weak Nullstellensatz and division by a positive power for compact common zero sets. For arbitrary common zero sets the exact extra condition is uniformity of the stalk exponents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤) (g : Coeff S ⊤)

theorem vanish_of_power {n : ℕ} (h : g ^ n ∈ ideal f) : VanishesOn D f g := by
  obtain ⟨c,e⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  intro y hy
  have he := congrArg ((B.ev y).comp (D.map ⊤)) e.symm
  simp only [RingHom.comp_apply,map_pow,map_sum,map_mul,hy,mul_zero,Finset.sum_const_zero] at he
  exact eq_zero_of_pow_eq_zero he

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))

include D H hs
theorem uniform_iff :
    let _ := Adic.ring D
    g ∈ (ideal f).radical ↔ ∃ n : ℕ, ∀ p, (global S p g) ^ n ∈ idealAt f p := by
  let _ := Adic.ring D
  dsimp only
  rw [Ideal.mem_radical_iff]
  exact exists_congr fun n => by
    rw [global_iff D f (g^n) H hs]
    simp only [map_pow]

include b
theorem bezout_iff :
    (∃ c : J → Coeff S ⊤, ∑ j, c j * f j = 1) ↔ zeroSet D f = ∅ := by
  rw [← Ideal.mem_span_range_iff_exists_fun]
  constructor
  · intro h
    have e := (zeroSet_iff D f 1).mp
      (vanish_of_power D f 1 (n := 1) (by rwa [pow_one]))
    exact Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
      one_ne_zero (by simpa only [Parameter.value,Functions.val,map_one] using e y hy)
  intro h
  apply (global_iff D f 1 H hs).mpr
  intro p
  rw [away D b f p (by rw [h]; exact notMem_empty _)]
  trivial

theorem compact_zero (k : IsCompact (zeroSet D f)) :
    VanishesOn D f g ↔
      ∃ (n : ℕ) (_ : 0 < n) (c : J → Coeff S ⊤), g^n = ∑ j, c j * f j := by
  constructor
  · intro h
    obtain ⟨n,hn,e⟩ := compact D b f g k
      (fun _ _ => Eventually.of_forall fun y hy => h ⟨y,hy⟩)
    have t : g^n ∈ ideal f := by
      apply (global_iff D f (g^n) H hs).mpr
      intro p
      by_cases hp : p ∈ zeroSet D f
      · rw [map_pow]
        exact e p hp
      rw [away D b f p hp]
      trivial
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp t
    exact ⟨n,hn,c,hc.symm⟩
  rintro ⟨n,_,c,e⟩
  exact vanish_of_power D f g (n := n) (Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,e.symm⟩)
end Oka.Grauert.Nullstellensatz
