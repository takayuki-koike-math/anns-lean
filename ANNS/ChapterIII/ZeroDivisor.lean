module

public import ANNS.ChapterIII.PrimeIncidence

/-! # ANNS III.2.64. The locally finite zero divisor and its support -/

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

open Components

theorem exponent_finite (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (P : PrimeSet R) : exponent P.val F ≠ ⊤ := by
  obtain ⟨x,hx⟩ := Weil.Component.nonempty P
  exact fun he ↦ hf x ((exponent_eq_top (hyper h P)).mp he x hx)

def amount (F : Family R) (P : PrimeSet R) : ℤ := (exponent P.val F).toNat

theorem amount_ne (h : IsComplexManifold R) (hf : NonvanishingGerms F) (P : PrimeSet R) :
    amount F P ≠ 0 ↔ P.val ⊆ zeros F := by
  rw [amount,Ne,Int.natCast_eq_zero,ENat.toNat_eq_zero,or_iff_left (exponent_finite h hf P)]
  exact exponent_nonzero (hyper h P)

theorem amount_component (h : IsComplexManifold R) (hf : NonvanishingGerms F) (P : PrimeSet R) :
    amount F P ≠ 0 ↔ P.val ∈ components R (zeros F) := by
  rw [amount_ne h hf]
  refine ⟨fun hs ↦ ?_,fun hc ↦ hc.1.2.2⟩
  obtain ⟨B,hb,hp⟩ := bigger (example_2_31_i h) (analytic_zeros F)
    (Z := P.val) ⟨P.property.1,P.property.2.1,hs⟩
  have he : P = (⟨B,prime_component h hf hb⟩ : PrimeSet R) := prime_eq h hp
  rw [he]
  exact hb

theorem admissible (h : IsComplexManifold R) (hf : NonvanishingGerms F) :
    Weil.Admissible (amount F) := by
  intro x
  obtain ⟨U,hu,hf'⟩ := locally_finite (example_2_31_i h) (analytic_zeros F) x
  let f : components R (zeros F) → PrimeSet R :=
    fun Q ↦ ⟨Q.val,prime_component h hf Q.property⟩
  refine ⟨U,hu,(hf'.image f).subset ?_⟩
  rintro P ⟨hn,he⟩
  exact ⟨⟨_,(amount_component h hf P).mp hn⟩,he,rfl⟩

def zeroDivisor (h : IsComplexManifold R) (hf : NonvanishingGerms F) : Weil.Divisor R :=
  ⟨amount F,admissible h hf⟩

theorem effective (h : IsComplexManifold R) (hf : NonvanishingGerms F) :
    Weil.Effective (zeroDivisor h hf) := fun _ ↦ Int.natCast_nonneg _

theorem support (h : IsComplexManifold R) (hf : NonvanishingGerms F) :
    Weil.support (zeroDivisor h hf) = zeros F := by
  ext x
  constructor
  · rintro ⟨P,hp,hx⟩
    exact (amount_ne h hf P).mp hp hx
  intro hx
  obtain ⟨A,ha,ha'⟩ := mem_sUnion.mp ((cover (example_2_31_i h) (analytic_zeros F)).ge hx)
  let P : PrimeSet R := ⟨A,prime_component h hf ha⟩
  exact ⟨P,(amount_component h hf P).mpr ha,ha'⟩

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
