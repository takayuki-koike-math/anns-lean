module

public import ANNSUedaBridge.WeldingParametrization

/-! # ANNS III.3.11. A positive matching from unparametrized boundary equality. -/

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

/-- Conformal traces with common boundary and opposite sides. Neither
orientation nor any smoothness of the matching is included. -/
structure Opposite (f g : ℂ → ℂ) : Prop extends Pair f g where
  inner : Immersed f inside
  outer : Immersed g outside
  collar : Outer g
  separate : DisjointSides f g

theorem Opposite.diff (a : Opposite f g) : DifferentiableOn ℂ (matching f g) rim :=
  a.toPair.diff (a.inner.mono rim_in) (a.outer.mono rim_out)

theorem Opposite.back (a : Opposite f g) : DifferentiableOn ℂ (matching g f) rim :=
  a.toPair.symm.diff (a.outer.mono rim_out) (a.inner.mono rim_in)

theorem Opposite.pos (a : Opposite f g) : Positive (matching f g) :=
  a.separate.positive a.collar a.maps a.eq a.diff a.inner a.outer

theorem Opposite.rev (a : Opposite f g) : Positive (matching g f) :=
  a.pos.inverse a.back.continuousOn a.toPair.symm.maps a.toPair.symm.left

theorem Opposite.diffeo (a : Opposite f g) (s : Smooth (matching f g))
    (w : Smooth (matching g f)) : Diffeo (matching f g) (matching g f) :=
  ⟨a.maps,a.toPair.symm.maps,a.left,a.toPair.symm.left,s,w,a.pos,a.rev⟩

theorem Opposite.nonanalytic (a : Opposite f g) (m : Maximal f)
    (p : DifferentiableOn ℂ f inside) : ¬ TraceAnalytic (matching f g) :=
  m.nonanalytic p a.collar a.maps a.pos a.eq

end Welding
end
end ANNS.ChapterIII.Dynamics
