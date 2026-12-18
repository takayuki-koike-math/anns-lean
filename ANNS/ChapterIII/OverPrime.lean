module

public import ANNS.ChapterIII.PullFamily
public import ANNS.ChapterIII.DivisorsAndEquations

/-! # ANNS III.2.64. Compatibility of global components with local prime factors under open restriction -/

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

open Fractions
open scoped nonZeroDivisors

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

theorem lies_pull (h : IsComplexManifold R) (k : IsComplexManifold T)
    {P : PrimeSet T} {B : PrimeSet R} {p : LocalRing T (i.val.base x)}
    (hp : Prime p) (hl : LiesOn B (openStalk i x p)) :
    LiesOn P p ↔ Weil.Over i B P := by
  have hp' := (MulEquiv.prime_iff (openStalk i x)).mpr hp
  have hn := pull_ne i (equation_ne k P)
  rw [lies_iff k]
  have ha : p ∣ (equation k P).germ (i.val.base x) ↔ openStalk i x p ∣
      (pullFamily i (equation k P)).germ x := by
    rw [pull_germ]
    exact ⟨map_dvd (openStalk i x),fun hd ↦ by
      simpa only [RingEquiv.symm_apply_apply] using map_dvd (openStalk i x).symm hd⟩
  rw [ha,factor_iff h hn hp' hl]
  change amount (pullFamily i (equation k P)) B ≠ 0 ↔ _
  rw [amount_component h hn,pull_zeros,equation_zeros]
  rfl

theorem exponent_pull (h : IsComplexManifold R) (k : IsComplexManifold T)
    {P : PrimeSet T} {B : PrimeSet R} (ho : Weil.Over i B P) (H : Family T) :
    exponent B.val (pullFamily i H) = exponent P.val H := by
  obtain ⟨x,hx⟩ := Weil.Component.nonempty B
  obtain ⟨q,hq,hl⟩ := exists_local_prime h (P := B) hx
  obtain ⟨p,rfl⟩ := (openStalk i x).surjective q
  have hp := (MulEquiv.prime_iff (openStalk i x)).mp hq
  have ht := (lies_pull i h k hp hl).mpr ho
  rw [← prime_order (hyper h B) B.property.2.1 _ hx hq hl,
    ← prime_order (hyper k P) P.property.2.1 _ (point_mem hp ht) hp ht,pull_germ,emult_transport]

theorem over_factor (h : IsComplexManifold R) (k : IsComplexManifold T)
    {H : Family T} (hn : NonvanishingGerms H) (B : PrimeSet R)
    (hm : amount (pullFamily i H) B ≠ 0) : ∃ P : PrimeSet T, Weil.Over i B P := by
  obtain ⟨x,hx⟩ := Weil.Component.nonempty B
  obtain ⟨q,hq,hl⟩ := exists_local_prime h (P := B) hx
  obtain ⟨p,rfl⟩ := (openStalk i x).surjective q
  have hp := (MulEquiv.prime_iff (openStalk i x)).mp hq
  have ht := (factor_iff h (pull_ne i hn) hq hl).mpr hm
  rw [pull_germ] at ht
  have hd : p ∣ H.germ (i.val.base x) := by
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (openStalk i x).symm ht
  obtain ⟨P,hP,_⟩ := global_prime k hn hp hd
  exact ⟨P,(lies_pull i h k hp hl).mp hP⟩

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
