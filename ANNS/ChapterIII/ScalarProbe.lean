module

public import ANNS.ChapterIII.DisplayTestFrame
public import ANNS.ChapterIII.ProbeIdentities

/-! # ANNS III.2.107. Smooth transfer of Schwartz probes to a bundle display -/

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

namespace Window

variable (W : Window a) (φ : 𝓢(H a.val.dim,ℂ))

def lift (x : X) : ℂ := (W.big.val x : ℂ) * φ (a.val.e x)

theorem smooth : P.SmoothOn ⊤ (W.lift φ) := by
  intro c z hz
  suffices ContDiffAt ℝ ∞ (W.lift φ ∘ c.val.e.symm) z from this.contDiffWithinAt
  by_cases hy : c.val.e.symm z ∈ a.val.base
  · have he := c.val.analytic hz (good_chart a.val.admitted (a.val.source hy))
    exact ((W.big.smooth c).contDiffAt (c.val.domain.isOpen.mem_nhds hz)).mul
      ((φ.smooth ⊤).contDiffAt.comp z (he.contDiffAt.restrict_scalars ℝ))
  · have hn : c.val.e.symm z ∈ (tsupport W.big.val)ᶜ := fun h ↦ hy (W.big.within_base h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(c.val.e.symm.continuousAt hz.1).eventually
      (isOpen_compl_iff.mpr (isClosed_tsupport _) |>.eventually_mem hn)] with t ht
    rw [Function.comp_apply,lift,image_eq_zero_of_notMem_tsupport ht,Complex.ofReal_zero,zero_mul]

theorem lift_eq {z : H a.val.dim} (hz : z ∈ a.val.domain)
    (hs : a.val.e.symm z ∈ tsupport W.small.val) :
    W.lift φ ∘ a.val.e.symm =ᶠ[𝓝 z] (φ : H a.val.dim → ℂ) := by
  filter_upwards [a.val.e.open_target.mem_nhds hz.1,
    (a.val.e.symm.continuousAt hz.1).eventually (W.plateau _ hs)] with t ht he
  rw [Function.comp_apply,lift,he,Complex.ofReal_one,one_mul,a.val.e.right_inv ht]

theorem smooth_conj : P.SmoothOn ⊤ (fun x ↦ conj (W.lift φ x)) :=
  fun c ↦ Complex.conjCLE.contDiff.comp_contDiffOn (W.smooth φ c)

def probe (i : Slot a.val.dim r p q) : Tests P p q :=
  scalarTest (W.smooth φ) p q (W.small.test i)

end Window

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
