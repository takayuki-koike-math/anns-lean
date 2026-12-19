module

public import ANNS.ChapterIII.LocalPrimeEquation

/-! # ANNS III.2.103. Every local generator has order at least one along its prime -/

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

theorem Cuts.span (hu : Cuts h P U u) :
    ∃ f : Sections R.space U,(∀ z : U,R.value z f = u z.val) ∧
      ∀ z : U,(vanishing R P.val).atPoint z.val = Ideal.span {germAt R z.property f} := by
  obtain ⟨f,he,hf⟩ := hu
  refine ⟨f,he,fun z ↦ ?_⟩
  let := ((corollary_2_5 h).2 z.val).2.1
  rw [equation_span h]
  exact Ideal.span_singleton_eq_span_singleton.mpr (hf z)

theorem Cuts.lower [NeZero n] (hu : Cuts h P U u) (a : h.chart.atlas.Pure n)
    (hx : x ∈ U) (hp : x ∈ P.val) : 1 ≤ h.chart.atlas.lelong (Poles.single ∘ u) x := by
  obtain ⟨f,he,hf⟩ := hu
  have ha := hf ⟨x,hx⟩
  have hn : germAt R hx f ≠ 0 := by
    intro hz
    exact equation_ne h P x (zero_dvd_iff.mp (hz ▸ ha.symm.dvd))
  have hv : ¬ IsUnit ((equation h P).germ x) :=
    show x ∈ zeros (equation h P) from (equation_zeros h P).ge hp
  have ho : ((1:ℕ) : ℕ∞) ≤ pointOrder (germAt R hx f) := by
    rw [le_pointOrder,pow_one]
    exact fun h' ↦ hv (ha.symm.isUnit h')
  have h1 : 1 ≤ (pointOrder (germAt R hx f)).toNat := by
    exact_mod_cast (ho.trans_eq (ENat.natCast_toNat (mt (pointOrder_top h).mp hn)).symm)
  rw [stalk_number (h := h) a hx he hn]
  exact_mod_cast h1

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
