module

public import ANNS.ChapterIII.DivisorTest

/-! # ANNS III.2.64. Finite products of local powers and omission of invertible factors -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

theorem one_family (R : LocRingSpC) :
    ∃ F : Family R, ∀ x, F.germ x = 1 :=
  ⟨Family.ofSection R 1,fun x ↦ map_one (germAt R (U := ⊤) (x := x) trivial)⟩

theorem power_family (F : Family R) (n : ℕ) :
    ∃ G : Family R, ∀ x, G.germ x = F.germ x ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using one_family R
  | succ n ih =>
    obtain ⟨G,hg⟩ := ih
    exact ⟨G.mul F,fun x ↦ by rw [pow_succ,← hg];rfl⟩

theorem finite_product {ι : Type} (s : Finset ι) (f : ι → Family R) (n : ι → ℕ) :
    ∃ G : Family R, ∀ x, G.germ x = ∏ i ∈ s, (f i).germ x ^ n i := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one_family R
  | @insert i s hi ih =>
    obtain ⟨G,hg⟩ := ih
    obtain ⟨H,hh⟩ := power_family (f i) (n i)
    exact ⟨H.mul G,fun x ↦ by rw [Finset.prod_insert hi,← hg,← hh];rfl⟩

def active (L : Weil.Divisor R) (x : R.space) : Finset (PrimeSet R) :=
  (Weil.finite_through L x).toFinset

theorem mem_active {L : Weil.Divisor R} {P : PrimeSet R} :
    P ∈ active L x ↔ L.val P ≠ 0 ∧ x ∈ P.val :=
  Set.Finite.mem_toFinset _

def product (h : IsComplexManifold R) (L : Weil.Divisor R) (x : R.space) : LocalRing R x :=
  ∏ P ∈ active L x, (equation h P).germ x ^ (L.val P).toNat

theorem near_product (h : IsComplexManifold R) (L : Weil.Divisor R) (x : R.space) :
    ∀ᶠ y in 𝓝 x, Associated (product h L y)
      (∏ P ∈ active L x, (equation h P).germ y ^ (L.val P).toNat) := by
  filter_upwards [Weil.near L x] with y hy
  have hs : active L y ⊆ active L x := fun _ hp ↦ mem_active.mpr (hy (mem_active.mp hp))
  rw [← Finset.prod_sdiff hs,mul_comm]
  apply associated_mul_unit_right
  apply IsUnit.prod_iff.mpr
  intro P hp
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hp
  apply IsUnit.pow
  by_contra he
  have e : y ∈ zeros (equation h P) := he
  rw [equation_zeros] at e
  exact hn (mem_active.mpr ⟨(mem_active.mp hx).1,e⟩)

def positiveEquations (h : IsComplexManifold R) (L : Weil.Divisor R) : Family R where
  germ := product h L
  local_eq x := by
    obtain ⟨G,hg⟩ := finite_product (active L x) (equation h) (fun P ↦ (L.val P).toNat)
    obtain ⟨U,hx,f,hf⟩ := G.local_eq x
    obtain ⟨W,hw,ho,hx'⟩ := mem_nhds_iff.mp (near_product h L x)
    let V : Opens R.space := ⟨W,ho⟩
    refine ⟨U ⊓ V,⟨hx,hx'⟩,cut inf_le_left f,fun p ↦ ?_⟩
    rw [germ_cut]
    apply Associated.trans _ (hf ⟨_,p.property.1⟩)
    rw [hg]
    exact hw p.property.2

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
