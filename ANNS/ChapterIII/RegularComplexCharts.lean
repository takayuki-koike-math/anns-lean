module

public import ANNS.ChapterIII.SourceTransition

/-! # ANNS III.2.96. All regular parametrizations induce the same complex orientation -/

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

def complexParam (x : s.domain.space) : OpenPartialHomeomorph (regularPart R A) (H p) :=
  s.lift.trans (b.coord x)

variable (x : s.domain.space) (y : u.domain.space)

def swapC := (s.complexParam b x).symm.trans (u.complexParam c y)

theorem swap_analytic : AnalyticOnNhd ℂ (s.swapC b u c x y) (s.swapC b u c x y).source := by
  intro z hz
  have hs : z ∈ (b.coord x).target := hz.1.1
  have ht : s.change u ((b.coord x).symm z) ∈ (c.coord y).source := hz.2.2
  have hg : (b.coord x).symm z ∈ s.good :=
    (s.change_source u _).mp ⟨hz.1.2,hz.2.1⟩
  have he := ((Atlas.coordinates (b.admitted x) (c.admitted y)
    ((b.coord x).map_target hs) ht).mp (s.change_regular u hg)).2
  change AnalyticAt ℂ _ (b.coord x ((b.coord x).symm z)) at he
  rw [(b.coord x).right_inv hs] at he
  exact he

theorem swap_biholomorphic :
    Biholomorphic (s.swapC b u c x y) (u.swapC c s b y x)
      (s.swapC b u c x y).source (s.swapC b u c x y).target := by
  let g := s.swapC b u c x y
  exact ⟨g.open_source,g.open_target,s.swap_analytic b u c x y,u.swap_analytic c s b y x,
    g.mapsTo,g.symm.mapsTo,fun _ hx ↦ g.left_inv hx,fun _ hy ↦ g.right_inv hy⟩

def swap := (s.param b x).symm.trans (u.param c y)

theorem swap_source {z : Model p} (hz : z ∈ (s.swap b u c x y).source) :
    Atlas.Paired.join p z ∈ (s.swapC b u c x y).source :=
  ⟨⟨hz.1.1.2,hz.1.2⟩,hz.2.1,hz.2.2.1⟩

theorem swap_eq :
    ⇑(s.swap b u c x y) = (Atlas.Paired.join p).symm ∘ (s.swapC b u c x y) ∘
      Atlas.Paired.join p := rfl

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
