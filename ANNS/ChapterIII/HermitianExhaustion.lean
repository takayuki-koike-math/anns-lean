module

public import ANNS.ChapterIII.AdjointGradientBound

/-! # ANNS III.2.107. An exhaustion by cutoffs in the original manifold topology -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

set_option backward.defeqAttrib.useBackward true

def radius (m : ℕ) := 1 / ((m:ℝ) + 1)

theorem radius_pos (m : ℕ) : 0 < radius m := by unfold radius; positivity

theorem radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

structure Exhaustion (g : Fundamental.Metric b) (P : Presentation A V r) where
  terms : ℕ → Cutoff P
  unit : ∀ i x, (terms i).val x ∈ Set.Icc 0 1
  small : ∀ i, Small g (radius i) (terms i).val
  exhaust : ∀ K : Set X, IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K, (terms i).val x = 1

omit [MeasurableSpace X] [BorelSpace X] in
theorem exhaustion (P : Presentation A V r) (hg : g.Complete) :
    Nonempty (Exhaustion g P) := by
  let := b.charted
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  let D := CompactExhaustion.choice X
  choose f h₁ he hs using fun i ↦ small_cutoffs g P hg (D.isCompact i) (radius_pos i)
  refine ⟨f,h₁,hs,fun K hK ↦ ?_⟩
  obtain ⟨j,hj⟩ := D.exists_superset_of_isCompact hK
  filter_upwards [eventually_ge_atTop j] with i hi
  exact fun x hx ↦ he i x (D.subset hi (hj hx))

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem zero_outside {u : Tests P p q} (hu : Supported u.val K) (hx : x ∉ K) :
    atFibre g h p q x u = 0 := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have he : a.val.e.symm z ∉ K := by
    change a.val.e.symm (a.val.e x) ∉ K
    rwa [a.val.e.left_inv (a.val.source ha)]
  rw [← norm_eq_zero,← sq_eq_zero_iff,atFibre_norm_sq,point_chart g h _ _ a ha,pointPair,hu a z he,
    fiber_zero,Complex.zero_re]

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
