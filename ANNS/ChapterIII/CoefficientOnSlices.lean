module

public import ANNS.ChapterIII.SliceTraceInequality
public import ANNS.ChapterIII.SiuAnalyticInputs

/-! # ANNS III.2.103. The infimum over a prime gives the rate at every transverse point -/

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

open Siu (divisorial weight_le)

variable (β : H n ≃L[ℂ] ℂ × H (n-1))
    {y : Model (n-1)} {t : ℂ} {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem Cuts.enough (hu : Cuts h P U u) (ht : IsIntegral h a C K P.val (n-1) T₀)
    (hn : 0 < n) (p : Data h.chart.atlas) {c : ℝ} (hc : c < divisorial h p.toGlobal P)
    (hi : V ≤ U) (hj : V ≤ p.domain q) :
    ∀ᵐ y ∂volume,Enough β (region ⟨n,a.coord q⟩ V) (u ∘ (a.coord q).symm)
      (p.function q ∘ (a.coord q).symm) (c * PotentialCurrent.factor) y := by
  filter_upwards [clean_ae ht q (proj β)] with y hy t ht hz
  let x := (a.coord q).symm (slice β y t)
  have hq : x ∈ (a.coord q).source := (a.coord q).map_target ht.1
  have hV : x ∈ V := ht.2
  have hx : x ∈ P.val := (hu.zero (hi hV)).mp hz
  have he : a.coord q x = slice β y t := (a.coord q).right_inv ht.1
  obtain ⟨hr,hs⟩ := hy x ⟨hx,hq⟩ (by rw [he,slice_base])
  refine ⟨hu.simple_order β hq (hi hV) he hr hs,?_⟩
  have hl := hc.trans_le (weight_le (number_nonneg a hn p.toGlobal) hx)
  rw [p.lelong_eq q (hj hV),lelong_chart (a.admitted q) hq] at hl
  change c < 2 * Real.pi * number (p.function q ∘ (a.coord q).symm) (a.coord q x) at hl
  rw [he] at hl
  rw [PotentialCurrent.factor,← div_eq_mul_inv]
  exact (div_lt_iff₀' (by positivity : 0 < 2 * Real.pi)).mpr hl

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
