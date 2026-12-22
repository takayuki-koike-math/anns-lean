module

public import ANNS.ChapterIII.LocalPrimeOrder
public import ANNS.ChapterIII.RegularPrimeSlices

/-! # ANNS III.2.103. Multiplicity of the local equation on an ordinary fibre -/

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

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

open Atlas.Potential
variable {P : Component R} {u : R.space → ℂ} {Ω : Opens (H n)}


variable (β : H n ≃L[ℂ] ℂ × H (n-1))
    {y : Model (n-1)} {t : ℂ} {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem Cuts.simple_order (hu : Cuts h P U u)
    (hx : x ∈ (a.coord q).source) (hv : x ∈ U) (he : a.coord q x = slice β y t)
    (hr : x ∈ regularPart R P.val) (ht : Transverse h a q (proj β) P.val x) :
    analyticOrderAt ((u ∘ (a.coord q).symm) ∘ slice β y) t = 1 := by
  obtain ⟨f,hf,hs⟩ := hu.span
  obtain ⟨e,he'⟩ := in_chart (h := h) hx
  obtain ⟨hg,hg'⟩ := he' hv f u hf
  have hd := radial_transverse β (hyper h P) hx hr ht (hs ⟨x,hv⟩) he'
  change radial (e (germAt R hv f)) (dir β) = 1 at hd
  rw [hg'] at hd
  rw [he] at hg
  exact (order_on_slice β _ y t hg).symm.trans (by simpa only [he] using hd)

theorem Cuts.on_line (hu : Cuts h P U u) (hy : Clean h a q (proj β) P y)
    (hx : x ∈ (a.coord q).source) (hv : x ∈ U) (he : a.coord q x = slice β y t)
    (ψ : H n → ℂ) :
    let w := (u ∘ (a.coord q).symm) ∘ slice β y
    analyticOrderAt w t ≠ ⊤ ∧ slicesOf h a P.val q (proj β) ψ y x =
      ((analyticOrderAt w t).toNat : ℂ) * ψ (slice β y t) := by
  have hb : base (proj β) (a.coord q x) = y := by rw [he,slice_base]
  by_cases hm : x ∈ P.val
  · obtain ⟨hr,ht⟩ := hy x ⟨hm,hx⟩ hb
    have ho := hu.simple_order β hx hv he hr ht
    have ht' : slicesOf h a P.val q (proj β) ψ y x = ψ (slice β y t) := by
      unfold slicesOf row
      rw [ite_eq_left (show x ∈ regularPart R P.val ∩ (a.coord q).source ∧
        (base (proj β) ∘ a.coord q) x = y from ⟨⟨hr,hx⟩,hb⟩),Function.comp_apply,he]
    simp [ht',ho]
  have hn : u x ≠ 0 := mt (hu.zero hv).mp hm
  have hg : ((u ∘ (a.coord q).symm) ∘ slice β y) t ≠ 0 := by
    simpa only [Function.comp_apply,← he,(a.coord q).left_inv hx] using hn
  dsimp only
  rw [analyticOrderAt_eq_zero.mpr (.inr hg)]
  refine ⟨by simp,?_⟩
  rw [ENat.toNat_zero,Nat.cast_zero,zero_mul]
  by_contra e
  exact hm (SmoothLocus.regularPart_sub P.property.1 (row_mem e).1.1)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
