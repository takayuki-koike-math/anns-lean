module

public import ANNS.ChapterIII.RegularOrientation
public import ANNS.ChapterIII.ComplexDensity

/-! # ANNS III.2.96. Jacobian law on an overlap between arbitrary proper sources -/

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

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

variable (u : Source R A) (c : u.smooth.chart.atlas.Pure p)
    [Nonempty (regularPart R A)]

variable (C : Centers h a) (g : Form h a C (p * 2))
    (x : s.domain.space) (y : u.domain.space) {z : Model p}

theorem density_swap (hz : z ∈ (s.swap b u c x y).source) :
    s.density h a b C g x z =
      (fderiv ℝ (s.swap b u c x y) z).det •
        u.density h a c C g y (s.swap b u c x y z) := by
  let q := s.project ((coord b x).symm z)
  let e := s.swap b u c x y
  have hs : z ∈ (coord b x).target := hz.1.1
  have ht : e z ∈ (coord c y).target := (e.map_source hz).1.1
  have hq : u.project ((coord c y).symm (e z)) ∈ (a.coord q).source := by
    rw [← s.swap_commutes b u c x y hz]
    exact a.mem q
  have he : s.view h a b x q =ᶠ[𝓝 z] u.view h a c y q ∘ e := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact congrArg (a.coord q) (s.swap_commutes b u c x y hw)
  have hd := (u.view_diff h a c y q ht hq).hasFDerivAt.comp z
    (s.swap_differentiable b u c x y hz).hasFDerivAt
  rw [s.density_chart h a b C x q g hs (a.mem q),
    u.density_chart h a c C y q g ht hq,he.eq_of_nhds,he.fderiv_eq,hd.fderiv]
  exact OrientedTopForm.pullback_coefficient (basis p)
    (((localForm h a C g q (u.view h a c y q (e z))).compContinuousLinearMap
      (fderiv ℝ (u.view h a c y q) (e z))).toAlternatingMap)
    (fderiv ℝ e z).toLinearMap

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
