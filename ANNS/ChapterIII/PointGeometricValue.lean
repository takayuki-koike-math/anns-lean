module

public import ANNS.ChapterIII.PointGeometricMass
public import ANNS.ChapterIII.DivisorCurrentExistence
public import ANNS.ChapterIII.CurvePrimePoints

/-! # ANNS III.2.142, (198)–(199). Evaluation on a prime divisor of a Riemann surface -/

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

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral


open DivisorCurrent Principal CurveIndex
variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure 1)
    (C : Centers h a) (K : CompactExhaustion R.space)

theorem on_point (P : Weil.Component R) (hx : x ∈ P.val)
    {T₀ : StrongDual ℂ (Test h a C K (0*2))}
    (ht : IsDivisorIntegral h a C K (single P) T₀)
    {q : R.space} (hq : x ∈ (a.coord q).source)
    {L : H 1 →L[ℂ] H 0} {ψ : H 1 → ℂ}
    {f : Test h a C K (0*2)} (hf : Horizontal h a C K q L ψ f) :
    T₀ f = ψ (a.coord q x) := by
  obtain ⟨F,hF,rfl⟩ := ht
  have hi : IsIntegral h a C K P.val 0 (F.term P) := (hF P).resolve_right
    (fun e => by have := e.1; simp [single_apply] at this)
  have hp := (prime_dimension h a P).2
  let d := zero_source (example_2_31_i h) P.property.1 hp
  have he : P.val = {x} := CurveIndex.singleton h ((pure_iff h.chart).mpr a) x P hx
  have ht' (z : (vanishing R P.val).base) : z.val = x := by
    have hz := (support_vanishing P.property.1).le z.property
    exact he.le hz
  have hx' := (support_vanishing P.property.1).ge hx
  let y : d.domain.space := (⟨x,hx'⟩ : (vanishing R P.val).base)
  have hs : Subsingleton (vanishing R P.val).base :=
    ⟨fun u v => Subtype.ext ((ht' u).trans (ht' v).symm)⟩
  let _ : Subsingleton d.domain.space := hs
  rw [F.single,hi.eq_current d (d.pure hp)]
  exact d.point_integral h a C K y (d.pure hp) hf (fun z => ht' z) hq

open Lelong Lelong.LocalFormula
variable {Ω : Opens (H 1)} {q : R.space}

theorem on_point_local (P : Weil.Component R) (hx : x ∈ P.val)
    {T₀ : StrongDual ℂ (Test h a C K (0*2))}
    (ht : IsDivisorIntegral h a C K (single P) T₀)
    (hq : x ∈ (a.coord q).source)
    {S : CoeffCurrent Ω} (hs : ReadsCurrent h a C K T₀ q S)
    (β : H 1 ≃L[ℂ] ℂ × H 0) (φ : Bidegree.Test Ω) :
    2 * rowAction β S φ = φ (a.coord q x) := by
  obtain ⟨w,hw⟩ := horizontal_exists h a C K q (proj β) (split_proj β)
    φ φ.contDiff (φ.tsupport_subset.trans hs.target) φ.hasCompactSupport
  rw [← hs.action β φ w hw]
  exact on_point h a C K P hx ht hq hw


end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry