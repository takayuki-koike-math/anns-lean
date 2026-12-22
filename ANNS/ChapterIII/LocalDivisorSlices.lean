module

public import ANNS.ChapterIII.LocalDivisorCount

/-! # ANNS III.2.139–140. Testing the actual integration current on a subdomain of a chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal

variable {F : Along.Family R} {P Q : Component R}

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5700

namespace LocalFormula

variable {h a C K} {q : R.space} {Ω : Opens (H n)} {g : R.space → ℂ}

variable (c : OnChart h a q F Ω g) (β : H n ≃L[ℂ] ℂ × H (n-1))
    {y : Model (n-1)} {t : ℂ}


theorem counted_nonzero {E : Divisor R} {L : H n →L[ℂ] H (n-1)} {ψ : H n → ℂ}
    (hn : counted h a E q L ψ y x ≠ 0) : ψ (a.coord q x) ≠ 0 := by
  intro he
  apply hn
  unfold counted
  refine Eq.trans (tsum_congr (g := fun _ ↦ (0:ℂ)) ?_) (by simp)
  intro P
  apply mul_eq_zero_of_right
  by_contra ht
  exact (row_mem ht).2.2 he

include c in
theorem to_line (hf : NonvanishingGerms F)
    (hy : OrdinarySlice h a q (proj β) F y)
    {ψ : H n → ℂ} (hs : tsupport ψ ⊆ Ω) {b : ℂ}
    (hb : HasSum (counted h a (zeroDivisor h hf) q (proj β) ψ y) b) :
    HasSum (fun t ↦ (OneVariable.multiplicity (localFn h a q g ∘ slice β y) t : ℂ) * ψ (slice β y t)) b := by
  let u := localFn h a q g ∘ slice β y
  let w := fun t ↦ (OneVariable.multiplicity u t : ℂ) * ψ (slice β y t)
  let l (z : Function.support w) := (a.coord q).symm (slice β y z.val)
  have hl (z : Function.support w) : slice β y z.val ∈ (a.coord q).target :=
    c.target (hs (subset_tsupport ψ (right_ne_zero_of_mul z.property)))
  have he (z : Function.support w) : a.coord q (l z) = slice β y z.val :=
    (a.coord q).right_inv (hl z)
  apply (hasSum_iff_hasSum_of_ne_zero_bij (f := counted h a (zeroDivisor h hf) q (proj β) ψ y)
    (g := w) l ?_ ?_ ?_).mp hb
  · intro z w hzw
    apply Subtype.ext
    have e := congrArg (fun r ↦ (β (a.coord q r)).1) hzw
    simpa only [he,slice_fst] using e
  · intro x hx
    obtain ⟨hm,hv⟩ := counted_member hx
    have ht := slice_of_base β hv
    have hz := hs (subset_tsupport ψ (counted_nonzero hx))
    have hg : (β (a.coord q x)).1 ∈ Function.support w :=
      fun e ↦ hx ((counted_on c β hf hy hm ht.symm hz ψ).2.trans e)
    refine ⟨⟨_,hg⟩,?_⟩
    change (a.coord q).symm (slice β y (β (a.coord q x)).1) = _
    rw [ht,(a.coord q).left_inv hm]
  · exact fun z ↦ (counted_on c β hf hy ((a.coord q).map_target (hl z)) (he z)
      (by rw [he]; exact hs (subset_tsupport ψ (right_ne_zero_of_mul z.property))) ψ).2

include c in
theorem slice_integral (hf : NonvanishingGerms F)
    {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀)
    {ψ : H n → ℂ} (hs : tsupport ψ ⊆ Ω)
    {w : Test h a C K ((n-1)*2)} (hg : Horizontal h a C K q (proj β) ψ w) :
    let v := fun y ↦ OneVariable.sumDirac (localFn h a q g ∘ slice β y) (ψ ∘ slice β y)
    Integrable v volume ∧ T₀ w = ∫ y, v y := by
  obtain ⟨v,hi,hh,he⟩ := ht.slices hg
  have hu : v =ᵐ[volume] fun y ↦
      OneVariable.sumDirac (localFn h a q g ∘ slice β y) (ψ ∘ slice β y) := by
    filter_upwards [hh,ordinary_slices hf ht q (proj β)] with t h hh'
    exact (to_line c β hf hh' hs h).tsum_eq.symm
  exact ⟨hi.congr hu,he.symm.trans (integral_congr_ae hu)⟩


end LocalFormula

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
