module

public import ANNS.ChapterIII.MassInvariant

/-! # ANNS III.2.100. The induced volume factor satisfies the real change of variables law across any two resolutions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic
variable (t : Source R A) (c : t.smooth.chart.atlas.Pure p)
    [Nonempty (regularPart R A)]
    (x : s.domain.space) (y : t.domain.space) {z : Model p}
    {u : H n → WithBot ℝ}

omit [Nonempty (regularPart R A)] in
theorem gram_as_volume (hz : z ∈ s.patch h a b q x) :
    (Frame.J (s.plane h a b q x z) : ℂ) =
      Frame.realize (p*2) (Frame.traceForm p n)
        (fun i ↦ fderiv ℝ (s.view h a b x q) z (basis p i)) := by
  rw [← Frame.trace_value,s.view_eq h a b x q]
  have he := (s.view_analytic h a b x q hz.1 hz.2).differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [(he.comp z (Atlas.Paired.join p).hasFDerivAt).fderiv]
  rfl

theorem swap_gram (hz : z ∈ (s.swap b t c x y).source) (hs : z ∈ s.patch h a b q x) :
    Frame.J (s.plane h a b q x z) = (fderiv ℝ (s.swap b t c x y) z).det *
      Frame.J (t.plane h a c q y (s.swap b t c x y z)) := by
  let e := s.swap b t c x y
  have ht : e z ∈ t.patch h a c q y :=
    ⟨(e.map_source hz).1.1,by
      change t.project ((coord c y).symm (s.swap b t c x y z)) ∈ _
      rw [← s.swap_commutes b t c x y hz]
      exact hs.2⟩
  have he : s.view h a b x q =ᶠ[𝓝 z] t.view h a c y q ∘ e := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact congrArg (a.coord q) (s.swap_commutes b t c x y hw)
  have hd := (t.view_diff h a c y q ht.1 ht.2).hasFDerivAt.comp z
    (s.swap_differentiable b t c x y hz).hasFDerivAt
  apply Complex.ofReal_injective
  rw [s.gram_as_volume h a b q x hs,Complex.ofReal_mul,t.gram_as_volume h a c q y ht,
    he.fderiv_eq,hd.fderiv,← Complex.real_smul]
  exact OrientedTopForm.pullback_coefficient (basis p)
    (((Frame.realize (p*2) (Frame.traceForm p n)).compContinuousLinearMap
      (fderiv ℝ (t.view h a c y q) (e z))).toAlternatingMap)
    (fderiv ℝ e z).toLinearMap

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
