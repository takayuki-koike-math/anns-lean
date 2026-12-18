module

public import Oka.BaseTensorFlat
public import Oka.FlatnessLength
public import Oka.BaseTensorModules
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! Local ring tests for finite order comparisons, using nilpotents and a local source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ArtinSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S A B E C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [CommRing E] [CommRing C]
open scoped TensorProduct

theorem shift_unit {x y : C} (u : IsUnit x) (h : y - x ∈ nilradical C) : IsUnit y := by
  obtain ⟨a,rfl⟩ := u
  have t := mem_nilradical.mp ((nilradical C).mul_mem_left (↑a⁻¹ : C) h)
  have j := a.isUnit.mul t.isUnit_one_add
  rw [mul_add,mul_one,← mul_assoc,Units.mul_inv,one_mul,add_sub_cancel] at j
  exact j

theorem local_of_nil [IsLocalRing A] [Nontrivial C] (f : A →+* C)
    (h : ∀ c : C, ∃ a, c - f a ∈ nilradical C) : IsLocalRing C := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro y
  obtain ⟨a,ha⟩ := h y
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with u | u
  · exact Or.inl (shift_unit (u.map f) ha)
  · refine Or.inr (shift_unit (u.map f) ?_)
    rw [map_sub,map_one,sub_sub_sub_cancel_left,← neg_sub]
    exact (nilradical C).neg_mem ha

theorem local_of_power [IsLocalRing A] [Nontrivial C] (f : A →+* C) (n : ℕ)
    (h : ∀ a ∈ maximalIdeal A ^ n, f a = 0) : IsLocalHom f := by
  constructor
  intro a ha
  by_contra z
  have e : IsNilpotent (f a) := ⟨n,by rw [← map_pow]; exact h _ (Ideal.pow_mem_pow z n)⟩
  exact e.not_isUnit ha
end Oka.Grauert.ArtinSquare
