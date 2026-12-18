module

public import ANNS.ChapterIII.PrimeExtension

/-! # ANNS III.2.64. Divisibility, effectiveness and equality up to local holomorphic units -/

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

theorem mul_ne (h : IsComplexManifold R) (hf : NonvanishingGerms F) (hg : NonvanishingGerms G) :
    NonvanishingGerms (F.mul G) := by
  intro x
  let := ((corollary_2_5 h).2 x).2.1
  exact mul_ne_zero (hf x) (hg x)

theorem zeroDivisor_mul (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (hg : NonvanishingGerms G) :
    zeroDivisor h (mul_ne h hf hg) = zeroDivisor h hf + zeroDivisor h hg := by
  apply Weil.ext
  intro P
  change amount (F.mul G) P = amount F P + amount G P
  rw [amount,amount,amount,exponent_mul (hyper h P) P.property.2.1,
    ENat.toNat_add (exponent_finite h hf P) (exponent_finite h hg P),Nat.cast_add]

theorem order_le (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (hg : NonvanishingGerms G) (P : PrimeSet R) :
    (zeroDivisor h hf).val P ≤ (zeroDivisor h hg).val P ↔ exponent P.val F ≤ exponent P.val G := by
  change amount F P ≤ amount G P ↔ _
  rw [amount,amount,Nat.cast_le,← Nat.cast_le (α := ℕ∞),
    ENat.natCast_toNat (exponent_finite h hf P),ENat.natCast_toNat (exponent_finite h hg P)]

theorem dvd_iff (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (hg : NonvanishingGerms G) :
    (∀ x, F.germ x ∣ G.germ x) ↔ Weil.Effective (zeroDivisor h hg - zeroDivisor h hf) := by
  have he (P : PrimeSet R) : 0 ≤ (zeroDivisor h hg - zeroDivisor h hf).val P ↔
      exponent P.val F ≤ exponent P.val G :=
    sub_nonneg.trans (order_le h hf hg P)
  constructor
  · intro hd P
    obtain ⟨x,hx⟩ := Weil.Component.nonempty P
    obtain ⟨p,hp,hl⟩ := exists_local_prime h (P := P) hx
    rw [he,← prime_order (hyper h P) P.property.2.1 F hx hp hl,
      ← prime_order (hyper h P) P.property.2.1 G hx hp hl]
    exact emultiplicity_le_emultiplicity_of_dvd_right (hd x)
  intro hc x
  obtain ⟨_,hd,hu⟩ := (corollary_2_5 h).2 x
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (hf x)).mpr
  intro p hp
  by_cases ht : p ∣ F.germ x
  · obtain ⟨P,hl,_⟩ := global_prime h hf hp ht
    have hm := point_mem hp hl
    rw [prime_order (hyper h P) P.property.2.1 F hm hp hl,
      prime_order (hyper h P) P.property.2.1 G hm hp hl]
    exact (he P).mp (hc P)
  rw [emultiplicity_eq_zero.mpr ht]
  exact bot_le

theorem associated_iff (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (hg : NonvanishingGerms G) :
    (∀ x, Associated (F.germ x) (G.germ x)) ↔ zeroDivisor h hf = zeroDivisor h hg := by
  constructor
  · intro he
    have hl := (dvd_iff h hf hg).mp fun x ↦ (he x).dvd
    have hr := (dvd_iff h hg hf).mp fun x ↦ (he x).symm.dvd
    exact Weil.ext fun P ↦ le_antisymm (sub_nonneg.mp (hl P)) (sub_nonneg.mp (hr P))
  intro he x
  let := ((corollary_2_5 h).2 x).2.1
  have hl : Weil.Effective (zeroDivisor h hg - zeroDivisor h hf) := by
    rw [he,sub_self];exact fun _ ↦ le_refl _
  have hr : Weil.Effective (zeroDivisor h hf - zeroDivisor h hg) := by
    rw [he,sub_self];exact fun _ ↦ le_refl _
  apply Ideal.span_singleton_eq_span_singleton.mp
  rw [le_antisymm_iff,Ideal.span_singleton_le_span_singleton,Ideal.span_singleton_le_span_singleton]
  exact ⟨(dvd_iff h hg hf).mpr hr x,(dvd_iff h hf hg).mpr hl x⟩

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
