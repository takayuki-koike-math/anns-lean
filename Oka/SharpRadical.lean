module

public import Oka.SharpOptimal

/-! On a Stein space a global radical equality for a finite tuple of equations is equivalent to a single global power containment. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤)
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))

omit [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] in
theorem radical_le :
    let _ := Adic.ring D
    (ideal f).radical ≤ vanishingIdeal D f := by
  let _ := Adic.ring D
  dsimp only
  intro g hg
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hg
  exact (vanishes_iff D f g).mpr (vanish_of_power D f g hn)

include b c H hs

theorem radical_iff_power :
    let _ := Adic.ring D
    (ideal f).radical = vanishingIdeal D f ↔ ∃ n : ℕ, vanishingIdeal D f ^ n ≤ ideal f := by
  let _ := Adic.ring D
  constructor
  · intro h
    obtain ⟨g,hg,k⟩ := optimal D b f c H hs
    rw [← h] at hg
    obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hg
    exact ⟨n,(k n).mp hn⟩
  rintro ⟨n,hn⟩
  refine le_antisymm (radical_le D f) fun g hg => ?_
  exact Ideal.mem_radical_iff.mpr ⟨n,hn (Ideal.pow_mem_pow hg n)⟩

theorem radical_iff_bounded :
    let _ := Adic.ring D
    (ideal f).radical = vanishingIdeal D f ↔ ∃ n : ℕ, ∀ y, index D b f y ≤ n := by
  let _ := Adic.ring D
  exact (radical_iff_power D b f c H hs).trans (exists_congr (global_power D b f H hs))

theorem global_nullstellensatz :
    (∀ g, VanishesOn D f g → ∃ (n : ℕ) (_ : 0 < n) (a : J → Coeff S ⊤),
      g ^ n = ∑ j, a j * f j) ↔ ∃ n : ℕ, ∀ y, index D b f y ≤ n := by
  constructor
  · intro h
    obtain ⟨g,hg,k⟩ := optimal_index D b f c H hs
    obtain ⟨n,_,a,e⟩ := h g ((vanishes_iff D f g).mp hg)
    exact ⟨n,(k n).mp (Ideal.mem_span_range_iff_exists_fun.mpr ⟨a,e.symm⟩)⟩
  rintro ⟨n,h⟩ g hg
  have hn := (global_power D b f H hs (n+1)).mpr fun y => (h y).trans (Nat.le_succ _)
  obtain ⟨a,e⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (hn (Ideal.pow_mem_pow ((vanishes_iff D f g).mpr hg) (n+1)))
  exact ⟨n+1,Nat.succ_pos _,a,e.symm⟩

theorem unbounded (h : ∀ n : ℕ, ∃ y, n < index D b f y) :
    ∃ g ∈ vanishingIdeal D f, ∀ n : ℕ, g ^ n ∉ ideal f := by
  obtain ⟨g,hg,k⟩ := optimal_index D b f c H hs
  refine ⟨g,hg,fun n hn => ?_⟩
  obtain ⟨y,hy⟩ := h n
  exact hy.not_ge ((k n).mp hn y)
end Oka.Grauert.Nullstellensatz
