module

public import ANNS.ChapterIII.NormalMonomial
public import ANNS.ChapterIII.StalkMultiplicity

/-! # ANNS III.2.69. Divisors of a power of a product of prime parameters, with their exponents. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

variable {S ι : Type} [CommRing S] [IsDomain S] {p : ι → S} {f : S}

theorem split_product [DecompositionMonoid S] (hp : ∀ i, Prime (p i)) (s : Finset ι)
    (n : ℕ) (hd : f ∣ (∏ i ∈ s, p i)^n) :
    ∃ α : ι → ℕ, Associated f (∏ i ∈ s, (p i)^(α i)) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.prod_empty,one_pow] at hd
    exact ⟨fun _ ↦ 0,by simp only [Finset.prod_empty,associated_one_iff_isUnit,isUnit_of_dvd_one hd]⟩
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,mul_pow] at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨k,_,hk⟩ := (dvd_prime_pow (hp j) n).mp ha
    obtain ⟨β,hβ⟩ := ih hb
    refine ⟨Function.update β j k,?_⟩
    rw [Finset.prod_insert hj,Function.update_self]
    have e : (∏ i ∈ s, p i ^ Function.update β j k i) = ∏ i ∈ s, p i ^ β i :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    rw [e]
    exact hk.mul_mul hβ

theorem exponent_product (hp : ∀ i, Prime (p i))
    (hne : ∀ i j, i ≠ j → ¬ p i ∣ p j) (s : Finset ι) (α : ι → ℕ)
    (i : ι) (hi : i ∈ s) :
    emultiplicity (p i) (∏ j ∈ s, p j ^ α j) = (α i : ℕ∞) := by
  have h1 := emult_one (hp i).squarefree (hp i) dvd_rfl
  rw [VanishingOrder.emult_product (hp i),Finset.sum_eq_single_of_mem i hi]
  · simp [emultiplicity_pow (hp i),h1]
  intro j _ hji
  rw [emultiplicity_pow (hp i),emultiplicity_eq_zero.mpr (hne i j hji.symm)]
  simp

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
