module

public import ANNSUedaBridge.WeldingAnnulus

/-! # ANNS III.3.11. Welding two one-sided charts assuming only smooth immersed traces. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

/-- Continuity up to each rim, holomorphicity in the interiors, smooth
boundary embeddings with common image, and separation. -/
structure Charts (f g : ℂ → ℂ) : Prop where
  disc : DiffContOnCl ℂ f (ball 0 1)
  annulus : DiffContOnCl ℂ g belt
  first : Loop f
  second : Loop g
  same : f '' rim = g '' rim
  sides : DisjointSides f g

theorem Charts.opposite (p : Charts f g) : Opposite f g :=
  ⟨p.first.pair p.second p.same,p.first.inner p.disc,p.second.outer p.annulus,
    p.second.exterior p.annulus,p.sides⟩

theorem Charts.diff (p : Charts f g) : DifferentiableOn ℂ f inside :=
  p.first.closed_disc p.disc

theorem Charts.smooth (p : Charts f g) : Diffeo (matching f g) (matching g f) :=
  p.opposite.of_loops p.first p.second

theorem Charts.nonanalytic (p : Charts f g) (v : Maximal f) :
    ¬ TraceAnalytic (matching f g) := p.opposite.nonanalytic v p.diff

theorem Charts.obstruction (p : Charts f g) (v : Maximal f)
    (t : μ ∈ rim) (w : Aperiodic μ) (h : Conjugates μ (matching f g) u)
    (m : MapsTo k rim rim) (b : Conjugates μ k u) : ¬ TraceAnalytic k :=
  v.rigidity p.diff p.opposite.collar p.smooth.maps p.smooth.pos
    p.opposite.eq p.smooth.surj t w h m b

end Welding
end
end ANNS.ChapterIII.Dynamics
