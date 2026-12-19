module

public import ANNS.ChapterIII.CountedOrder
public import ANNS.ChapterI.LelongPoincare

/-! # ANNS III.2.99. Reindexing the slice integral by its ordinary one-variable zeros -/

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

variable {h a C K} {q : R.space}
    (β : H n ≃L[ℂ] ℂ × H (n-1))
    {f : Sections R.space ⊤} {y : Model (n-1)} {t : ℂ}



theorem counted_member {D : Divisor R} {L : H n →L[ℂ] H (n-1)} {ψ : H n → ℂ}
    (hn : counted h a D q L ψ y x ≠ 0) :
    x ∈ (a.coord q).source ∧ base L (a.coord q x) = y := by
  by_contra e
  apply hn
  unfold counted
  refine Eq.trans (tsum_congr (g := fun _ ↦ (0:ℂ)) ?_) (by simp)
  intro P
  apply mul_eq_zero_of_right
  by_contra he
  have hm := row_mem he
  exact e ⟨hm.1.2,hm.2.1⟩

theorem OrdinarySlice.finite (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (hy : OrdinarySlice h a q (proj β) (Along.Family.ofSection R f) y)
    (ht : slice β y t ∈ (a.coord q).target) :
    analyticOrderAt (localValue h a q f ∘ slice β y) t ≠ ⊤ :=
  (counted_on β hf hy ((a.coord q).map_target ht) ((a.coord q).right_inv ht)
    (fun _ ↦ 0)).1

theorem to_line (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (hy : OrdinarySlice h a q (proj β) (Along.Family.ofSection R f) y)
    {ψ : H n → ℂ} (hs : tsupport ψ ⊆ (a.coord q).target) {b : ℂ}
    (hb : HasSum (counted h a (zeroDivisor h hf) q (proj β) ψ y) b) :
    HasSum (fun t ↦ (OneVariable.multiplicity (localValue h a q f ∘ slice β y) t : ℂ) * ψ (slice β y t)) b := by
  let u := localValue h a q f ∘ slice β y
  let g := fun t ↦ (OneVariable.multiplicity u t : ℂ) * ψ (slice β y t)
  let l (z : Function.support g) := (a.coord q).symm (slice β y z.val)
  have hl (z : Function.support g) : slice β y z.val ∈ (a.coord q).target :=
    hs (subset_tsupport ψ (right_ne_zero_of_mul z.property))
  have he (z : Function.support g) : a.coord q (l z) = slice β y z.val :=
    (a.coord q).right_inv (hl z)
  apply (hasSum_iff_hasSum_of_ne_zero_bij (f := counted h a (zeroDivisor h hf) q (proj β) ψ y)
    (g := g) l ?_ ?_ ?_).mp hb
  · intro z w hzw
    apply Subtype.ext
    have e := congrArg (fun r ↦ (β (a.coord q r)).1) hzw
    simpa only [he,slice_fst] using e
  · intro x hx
    obtain ⟨hm,hv⟩ := counted_member hx
    have ht := slice_of_base β hv
    have hg : (β (a.coord q x)).1 ∈ Function.support g :=
      fun e ↦ hx ((counted_on β hf hy hm ht.symm ψ).2.trans e)
    refine ⟨⟨_,hg⟩,?_⟩
    change (a.coord q).symm (slice β y (β (a.coord q x)).1) = _
    rw [ht,(a.coord q).left_inv hm]
  · exact fun z ↦ (counted_on β hf hy ((a.coord q).map_target (hl z)) (he z) ψ).2

theorem slice_integral (hf : NonvanishingGerms (Along.Family.ofSection R f))
    {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (ht : IsDivisorIntegral h a C K (zeroDivisor h hf) T₀)
    {ψ : H n → ℂ} (hs : tsupport ψ ⊆ (a.coord q).target)
    {g : Test h a C K ((n-1)*2)} (hg : Horizontal h a C K q (proj β) ψ g) :
    let v := fun y ↦ OneVariable.sumDirac (localValue h a q f ∘ slice β y) (ψ ∘ slice β y)
    Integrable v volume ∧ T₀ g = ∫ y, v y := by
  obtain ⟨v,hi,hh,he⟩ := ht.slices hg
  have hu : v =ᵐ[volume] fun y ↦
      OneVariable.sumDirac (localValue h a q f ∘ slice β y) (ψ ∘ slice β y) := by
    filter_upwards [hh,ordinary_slices hf ht q (proj β)] with t h hh'
    exact (to_line β hf hh' hs h).tsum_eq.symm
  exact ⟨hi.congr hu,he.symm.trans (integral_congr_ae hu)⟩

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
