module

public import Oka.SharpRadical

/-! The least exponent of an individual section. It is upper semicontinuous, with analytic jump loci when the structure sheaf is coherent. -/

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
variable (f : J → Coeff S ⊤) (g : Coeff S ⊤)
variable (hg : g ∈ vanishingIdeal D f)

include b hg
theorem exponent_exists (p : Y) : ∃ n : ℕ, global S p g ^ n ∈ idealAt f p := by
  let _ := StalkRing.ring D p
  exact Ideal.mem_radical_iff.mp (germ_zero_le D b f p (Ideal.mem_map_of_mem _ hg))

def exponent (p : Y) := Nat.find (exponent_exists D b f g hg p)

theorem exponent_le (p : Y) (n : ℕ) :
    exponent D b f g hg p ≤ n ↔ global S p g ^ n ∈ idealAt f p := by
  let _ := StalkRing.ring D p
  refine ⟨fun hn => ?_,Nat.find_min' (exponent_exists D b f g hg p)⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add]
  exact Ideal.mul_mem_right _ _ (Nat.find_spec (exponent_exists D b f g hg p))

theorem exponent_bound (p : Y) : exponent D b f g hg p ≤ index D b f p :=
  (exponent_le D b f g hg p _).mpr ((test_power D b f p _).mp le_rfl _
    (germ_zero_le D b f p (Ideal.mem_map_of_mem _ hg)))

theorem exponent_upper (p : Y) :
    ∀ᶠ y in 𝓝 p, exponent D b f g hg y ≤ exponent D b f g hg p := by
  filter_upwards [near_power f g p _ ((exponent_le D b f g hg p _).mp le_rfl)] with y hy
  exact (exponent_le D b f g hg y _).mpr hy

theorem exponent_jump (hs : Coherent S (SheafOfModules.unit S)) (n : ℕ) :
    AnalyticSubset B {y | n < exponent D b f g hg y} := by
  have e : {y | n < exponent D b f g hg y} = missing f (g^n) := by
    ext y
    simp only [missing,Set.mem_ofPred_eq,lt_iff_not_ge,exponent_le]
    constructor
    · intro h
      exact ⟨trivial,by rw [map_pow]; exact h⟩
    rintro ⟨_,h⟩
    rw [map_pow] at h
    exact h
  rw [e,analytic_iff_equations]
  exact fun _ => equations D b hs f _ trivial
end Oka.Grauert.Nullstellensatz
