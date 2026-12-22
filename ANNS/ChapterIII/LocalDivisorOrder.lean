module

public import ANNS.ChapterIII.DivisorEquationLog
public import ANNS.ChapterIII.LelongPoincareManifold

/-! # ANNS III.2.139–140. Weil multiplicity on a slice from an arbitrary local equation of the germ family -/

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


structure OnChart (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (q : R.space) (F : Along.Family R) (Ω : Opens (H n)) (g : R.space → ℂ) : Prop where
  target : (Ω : Set (H n)) ⊆ (a.coord q).target
  equation : ∃ (U : Opens R.space) (f : Sections R.space U),
    (∀ z ∈ Ω, (a.coord q).symm z ∈ U) ∧
    (∀ p : U, R.value p f = g p.val) ∧
    ∀ p : U, Associated (F.germ p.val) (germAt R p.property f)

abbrev localFn (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (q : R.space) (g : R.space → ℂ) := g ∘ (a.coord q).symm

theorem OnChart.analytic (c : OnChart h a q F Ω g) :
    AnalyticOnNhd ℂ (localFn h a q g) Ω := by
  obtain ⟨U,f,hs,hv,_⟩ := c.equation
  intro z hz
  obtain ⟨e,he⟩ := in_chart (h:=h) ((a.coord q).map_target (c.target hz))
  simpa only [(a.coord q).right_inv (c.target hz)] using (he (hs z hz) f g hv).choose

theorem OnChart.zeros (c : OnChart h a q F Ω g) (hx : x ∈ (a.coord q).source)
    (hz : a.coord q x ∈ Ω) : x ∈ Along.zeros F ↔ g x = 0 := by
  obtain ⟨U,f,hs,hv,he⟩ := c.equation
  have hu := hs _ hz
  rw [(a.coord q).left_inv hx] at hu
  exact (value_zero_iff he ⟨x,hu⟩).trans (by rw [hv])

theorem OnChart.read_order (c : OnChart h a q F Ω g)
    (β : H n ≃L[ℂ] ℂ × H (n-1)) (hf : NonvanishingGerms F)
    (hr : Ordinary h a q (proj β) F P x) (hx : x ∈ (a.coord q).source)
    {y : Model (n-1)} {t : ℂ} (he : a.coord q x = slice β y t) (hz : a.coord q x ∈ Ω) :
    analyticOrderAt (localFn h a q g ∘ slice β y) t = exponent P.val F := by
  obtain ⟨U,f,hs,heq,ha⟩ := c.equation
  have hm := hs _ hz
  rw [(a.coord q).left_inv hx] at hm
  obtain ⟨e,he'⟩ := in_chart (h := h) hx
  obtain ⟨hg,hf'⟩ := he' hm f g heq
  have hu := equation_span h P x
  have hd := radial_transverse β (hyper h P) hx hr.1 hr.2.2 hu he'
  have hv := transverse_line (hyper h P) (exponent_cast h hf P)
    ⟨hr.member,hr.2.1⟩ hu e (dir β) hd
  have ha' : radial (e (germAt R hm f)) (dir β) = exponent P.val F := by
    rw [← disc_point,pointOrder_associated ((ha ⟨x,hm⟩).symm.map (disc e (dir β))),disc_point]
    exact hv
  rw [hf'] at ha'
  rw [he] at hg
  exact (order_on_slice β (localFn h a q g) y t hg).symm.trans
    (by simpa only [localFn,he] using ha')

end LocalFormula

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
