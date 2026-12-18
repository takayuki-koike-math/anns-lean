module

public import Oka.SharpInterpolation
public import Oka.SharpDiscrete
public import Oka.SharpWitness

/-! Simultaneous attainment of all nilpotence indices on a closed discrete set, and of the optimal global exponent by one function. -/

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

include b c H hs

theorem attain {E : Set Y} (d : Remmert.Isolated E) :
    ∃ g ∈ vanishingIdeal D f, ∀ y : E, ∀ n : ℕ,
      global S y.val g ^ n ∈ idealAt f y.val ↔ index D b f y.val ≤ n := by
  choose a ha k hk using fun y : E => witness D b f y.val
  obtain ⟨g,hg,e⟩ := interpolate_radical D b c d k H hs f a ha
  refine ⟨g,hg,fun y => hk y _ ?_ (e y)⟩
  exact germ_zero_le D b f y.val (Ideal.mem_map_of_mem _ hg)

theorem optimal :
    ∃ g ∈ vanishingIdeal D f, ∀ n : ℕ, g ^ n ∈ ideal f ↔ vanishingIdeal D f ^ n ≤ ideal f := by
  obtain ⟨E,d,he⟩ := detecting_set _ (upper D b f)
  obtain ⟨g,hg,k⟩ := attain D b f c H hs d
  refine ⟨g,hg,fun n => ⟨fun h => (global_power D b f H hs n).mpr ((he n).mp ?_),
    fun h => h (Ideal.pow_mem_pow hg n)⟩⟩
  intro y
  apply (k y n).mp
  rw [← map_pow]
  exact (global_iff D f _ H hs).mp h y.val

theorem optimal_index :
    ∃ g ∈ vanishingIdeal D f, ∀ n : ℕ, g ^ n ∈ ideal f ↔ ∀ y, index D b f y ≤ n := by
  obtain ⟨g,hg,k⟩ := optimal D b f c H hs
  exact ⟨g,hg,fun n => (k n).trans (global_power D b f H hs n)⟩
end Oka.Grauert.Nullstellensatz
