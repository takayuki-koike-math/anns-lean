module

public import Oka.SharpMultiplier
public import Oka.SharpRadical

/-! Division after multiplication by a function congruent to 1 on a discrete family of infinitesimal neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening Presentation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤)
variable {E : Set Y} (d : Remmert.Isolated E) (n : E → ℕ)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
variable (f : J → Coeff S ⊤) (g : Coeff S ⊤)

include b c d H hs

theorem clear (h : ∀ y : E, global S y.val g ∈ idealAt f y.val) :
    ∃ r : Coeff S ⊤, r * g ∈ ideal f ∧ ∀ y : E, global S y.val r - 1 ∈ maximal D y.val ^ n y := by
  let w := project (M := SheafOfModules.unit S) (I := J) f
  have he (y : E) : ∃ (V : Opens Y), y.val ∈ V ∧
      ∃ t, action w V t = rst (SheafOfModules.unit S) le_top g := by
    obtain ⟨V,i,hv,a,ha⟩ := (combination trivial f g).mp (h y)
    exact ⟨V,hv,a,ha.symm⟩
  obtain ⟨r,⟨t,ht⟩,e⟩ := multiplier_lift D b c d n H hs (tuples_coherent hs) hs w g he
  refine ⟨r,Ideal.mem_span_range_iff_exists_fun.mpr ⟨t,?_⟩,e⟩
  change (∑ j, t j * ρ S (le_top : (⊤ : Opens Y) ≤ ⊤) (f j)) = r * g at ht
  simpa only [Transfer.ρ_id] using ht

theorem divide_power {k : ℕ} (hk : 0 < k) (h : ∀ y : E, global S y.val g ^ k ∈ idealAt f y.val) :
    ∃ z : Coeff S ⊤, z ^ k ∈ ideal f ∧ ∀ y : E,
      global S y.val z - global S y.val g ∈ maximal D y.val ^ n y := by
  have e (y : E) : global S y.val (g ^ k) ∈ idealAt f y.val := by
    rw [map_pow]
    exact h y
  obtain ⟨r,hr,he⟩ := clear D b c d n H hs f _ e
  let _ := Adic.ring D
  refine ⟨r*g,?_,fun y => ?_⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [mul_pow,pow_succ,mul_assoc]
    exact Ideal.mul_mem_left _ _ hr
  rw [map_mul,← sub_one_mul]
  exact Ideal.mul_mem_right _ _ (he y)

theorem common_jets {k : ℕ} (h : ∀ y : E, index D b f y.val ≤ k) (hg : g ∈ vanishingIdeal D f) :
    ∃ z : Coeff S ⊤, z ^ (k+1) ∈ ideal f ∧ ∀ y : E,
      global S y.val z - global S y.val g ∈ maximal D y.val ^ n y := by
  apply divide_power D b c d n H hs f g (Nat.succ_pos k)
  intro y
  exact (test_power D b f y.val _).mp ((h y).trans (Nat.le_succ _)) _
    (germ_zero_le D b f _ (Ideal.mem_map_of_mem _ hg))
end Oka.Grauert.Nullstellensatz
