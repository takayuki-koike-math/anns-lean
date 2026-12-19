module

public import ANNS.ChapterIII.OrdinarySlices

/-! # ANNS III.2.99. The analytic order of the one-variable restriction equals the Weil multiplicity -/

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

def value (f : Sections R.space ⊤) (x : R.space) := atPointValue R x f

def localValue (q : R.space) (f : Sections R.space ⊤) := value f ∘ (a.coord q).symm

theorem analytic_value (q : R.space) (f : Sections R.space ⊤) :
    AnalyticOnNhd ℂ (localValue h a q f) (a.coord q).target := by
  intro z hz
  obtain ⟨hh,_⟩ := in_param (h := h) (a := a) (q := q) (U := ⊤)
    (⟨z,hz⟩ : domain h a q) trivial f (value f) (fun _ ↦ rfl)
  exact hh

variable {h a} {q : R.space} {L : H n →L[ℂ] H p}

theorem Ordinary.order (β : H n ≃L[ℂ] ℂ × H p)
    (f : Sections R.space ⊤) (hf : NonvanishingGerms (Along.Family.ofSection R f))
    (hr : Ordinary h a q (proj β) (Along.Family.ofSection R f) P x)
    (hx : x ∈ (a.coord q).source) {y : Model p} {t : ℂ} (he : a.coord q x = slice β y t) :
    analyticOrderAt (localValue h a q f ∘ slice β y) t =
      exponent P.val (Along.Family.ofSection R f) := by
  obtain ⟨e,he'⟩ := in_chart (h := h) hx
  obtain ⟨hg,hf'⟩ := he' (V := ⊤) trivial f (value f) (fun _ ↦ rfl)
  have hu := equation_span h P x
  have hd := radial_transverse β (hyper h P) hx hr.1 hr.2.2 hu he'
  have hv := transverse_line (hyper h P) (exponent_cast h hf P)
    ⟨hr.member,hr.2.1⟩ hu e (dir β) hd
  change radial (e (germAt R (U := ⊤) (show x ∈ (⊤ : Opens R.space) from trivial) f))
    (dir β) = _ at hv
  rw [hf'] at hv
  rw [he] at hg
  have hc := order_on_slice β (localValue h a q f) y t hg
  exact hc.symm.trans (by simpa only [localValue,he] using hv)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
