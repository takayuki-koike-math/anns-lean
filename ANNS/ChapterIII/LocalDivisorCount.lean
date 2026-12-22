module

public import ANNS.ChapterIII.LocalDivisorOrder

/-! # ANNS III.2.139–140. An ordinary slice counts the zeros of its local defining function with multiplicity -/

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

include c in
theorem counted_on (hf : NonvanishingGerms F)
    (hy : OrdinarySlice h a q (proj β) F y)
    (hx : x ∈ (a.coord q).source) (he : a.coord q x = slice β y t) (hz : a.coord q x ∈ Ω)
    (ψ : H n → ℂ) :
    let u := localFn h a q g ∘ slice β y
    analyticOrderAt u t ≠ ⊤ ∧
      counted h a (zeroDivisor h hf) q (proj β) ψ y x =
        ((analyticOrderAt u t).toNat : ℂ) * ψ (slice β y t) := by
  have hb : base (proj β) (a.coord q x) = y := by rw [he,slice_base]
  by_cases hm : x ∈ Weil.support (zeroDivisor h hf)
  · obtain ⟨P,hp,hxP⟩ := hm
    have hr := hy P hp x ⟨hxP,hx⟩ hb
    constructor
    · rw [c.read_order β hf hr hx he hz]
      exact exponent_finite h hf P
    rw [counted_single _ _ _ P (fun _ hq hn ↦ hr.only hf hq hn),c.read_order β hf hr hx he hz]
    have hu : slicesOf h a P.val q (proj β) ψ y x = ψ (slice β y t) := by
      unfold slicesOf row
      rw [ite_eq_left (show x ∈ regularPart R P.val ∩ (a.coord q).source ∧
        (base (proj β) ∘ a.coord q) x = y from ⟨⟨hr.1,hx⟩,hb⟩),Function.comp_apply,he]
    rw [hu]
    change ((↑(exponent P.val F).toNat : ℤ) : ℂ) * _ = _
    rw [Int.cast_natCast]
  have hn : g x ≠ 0 := by
    rw [Principal.support] at hm
    exact fun e ↦ hm ((c.zeros hx hz).mpr e)
  have hv : (localFn h a q g ∘ slice β y) t ≠ 0 := by
    simp only [Function.comp_apply,localFn,← he,(a.coord q).left_inv hx,hn,ne_eq,not_false_eq_true]
  dsimp only
  rw [analyticOrderAt_eq_zero.mpr (.inr hv)]
  refine ⟨by simp,?_⟩
  simp only [ENat.toNat_zero,Nat.cast_zero,zero_mul,counted]
  refine Eq.trans (tsum_congr (g := fun _ ↦ (0:ℂ)) ?_) (by simp)
  intro P
  by_cases hp : (zeroDivisor h hf).val P = 0
  · simp [hp]
  apply mul_eq_zero_of_right
  by_contra hd
  exact hm ⟨P,hp,SmoothLocus.regularPart_sub P.property.1 (row_mem hd).1.1⟩

include c in
theorem finite_slice (hf : NonvanishingGerms F)
    (hy : OrdinarySlice h a q (proj β) F y) (ht : slice β y t ∈ Ω) :
    analyticOrderAt (localFn h a q g ∘ slice β y) t ≠ ⊤ :=
  (counted_on c β hf hy ((a.coord q).map_target (c.target ht))
    ((a.coord q).right_inv (c.target ht)) (by rw [(a.coord q).right_inv (c.target ht)]; exact ht)
    (fun _ ↦ 0)).1

include c in
theorem regular (hf : NonvanishingGerms F) :
    DivisorMetric.RegularOn Ω (localFn h a q g) := by
  refine ⟨c.analytic,fun z hz => ?_⟩
  let u := a.coord q
  have hx := u.map_target (c.target hz)
  have ht : Tendsto u (𝓝 (u.symm z)) (𝓝 z) := by
    simpa only [u.right_inv (c.target hz)] using (u.continuousAt hx).tendsto
  by_contra he
  apply hf (u.symm z)
  apply (interior_zeros h).mp
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ht.eventually (not_frequently.mp he),u.open_source.mem_nhds hx,
    ht (Ω.isOpen.mem_nhds hz)] with x hx' hxS hΩ
  apply (c.zeros hxS hΩ).mpr
  simpa only [localFn,Function.comp_apply,u,(a.coord q).left_inv hxS,not_not] using hx'

end LocalFormula

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
