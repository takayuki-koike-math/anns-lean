module

public import ANNS.ChapterIII.SliceMultiplicity
public import ANNS.ChapterIII.PrimeSectionDivisor

/-! # ANNS III.2.99. The individual weights on an ordinary slice, including points which are not zeros -/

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

theorem counted_on (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (hy : OrdinarySlice h a q (proj β) (Along.Family.ofSection R f) y)
    (hx : x ∈ (a.coord q).source) (he : a.coord q x = slice β y t) (ψ : H n → ℂ) :
    let u := localValue h a q f ∘ slice β y
    analyticOrderAt u t ≠ ⊤ ∧
      counted h a (zeroDivisor h hf) q (proj β) ψ y x =
        ((analyticOrderAt u t).toNat : ℂ) * ψ (slice β y t) := by
  let G := Along.Family.ofSection R f
  have hb : base (proj β) (a.coord q x) = y := by rw [he,slice_base]
  by_cases hm : x ∈ Weil.support (zeroDivisor h hf)
  · obtain ⟨P,hp,hxP⟩ := hm
    have hr := hy P hp x ⟨hxP,hx⟩ hb
    constructor
    · rw [hr.order β f hf hx he]
      exact exponent_finite h hf P
    rw [counted_single _ _ _ P (fun _ hq hn ↦ hr.only hf hq hn),hr.order β f hf hx he]
    have hu : slicesOf h a P.val q (proj β) ψ y x = ψ (slice β y t) := by
      unfold slicesOf row
      rw [ite_eq_left (show x ∈ regularPart R P.val ∩ (a.coord q).source ∧
        (base (proj β) ∘ a.coord q) x = y from ⟨⟨hr.1,hx⟩,hb⟩),Function.comp_apply,he]
    rw [hu]
    change ((↑(exponent P.val G).toNat : ℤ) : ℂ) * _ = _
    rw [Int.cast_natCast]
  have hn : value f x ≠ 0 := by
    rw [Principal.support] at hm
    exact fun e ↦ hm ((mem_zerosOf f x).mpr e)
  have hv : (localValue h a q f ∘ slice β y) t ≠ 0 := by
    simp only [Function.comp_apply,localValue,← he,(a.coord q).left_inv hx,hn,ne_eq,not_false_eq_true]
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

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
