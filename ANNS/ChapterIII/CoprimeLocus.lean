module

public import ANNS.ChapterIII.RecoverCoefficients

/-! # ANNS III.2.64. Openness of coprimality via the common components of the two divisors -/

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

theorem factor_iff (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    {p : LocalRing R x} (hp : Prime p) {P : PrimeSet R} (hl : LiesOn P p) :
    p ∣ F.germ x ↔ (zeroDivisor h hf).val P ≠ 0 := by
  rw [show (zeroDivisor h hf).val P = amount F P from rfl,amount_ne h hf,
    ← exponent_nonzero (hyper h P),← prime_order (hyper h P) P.property.2.1 _ (point_mem hp hl) hp hl,
    ne_eq,emultiplicity_eq_zero,not_not]

theorem coprime_iff (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (hg : NonvanishingGerms G) (x : R.space) :
    IsRelPrime (F.germ x) (G.germ x) ↔
      ∀ P ∈ Weil.through (zeroDivisor h hf) x, P ∉ Weil.through (zeroDivisor h hg) x := by
  obtain ⟨_,hd,hu⟩ := (corollary_2_5 h).2 x
  constructor
  · intro hr P ha hb
    obtain ⟨p,hp,hl⟩ := exists_local_prime h (P := P) ha.2
    exact hp.not_isUnit (hr ((factor_iff h hf hp hl).mpr ha.1) ((factor_iff h hg hp hl).mpr hb.1))
  intro hc
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (hf x)).mpr
  intro p ha hb hp
  obtain ⟨P,hl,_⟩ := global_prime h hf hp ha
  have hx := point_mem hp hl
  exact hc P ⟨(factor_iff h hf hp hl).mp ha,hx⟩ ⟨(factor_iff h hg hp hl).mp hb,hx⟩

theorem coprime_open (h : IsComplexManifold R) (hf : NonvanishingGerms F)
    (hg : NonvanishingGerms G) (hc : IsRelPrime (F.germ x) (G.germ x)) :
    ∀ᶠ y in 𝓝 x, IsRelPrime (F.germ y) (G.germ y) := by
  filter_upwards [Weil.near (zeroDivisor h hf) x,Weil.near (zeroDivisor h hg) x] with y hy hy'
  exact (coprime_iff h hf hg y).mpr fun P ha hb ↦
    (coprime_iff h hf hg x).mp hc P (hy ha) (hy' hb)

theorem positive_negative_coprime (h : IsComplexManifold R) (L : Weil.Divisor R) (x : R.space) :
    IsRelPrime (product h L x) (product h (-L) x) := by
  apply (coprime_iff h (product_ne h L) (product_ne h (-L)) x).mpr
  intro P ha hb
  have he := ha.1
  have hf := hb.1
  rw [recover] at he hf
  change ((-L.val P).toNat : ℤ) ≠ 0 at hf
  omega

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
