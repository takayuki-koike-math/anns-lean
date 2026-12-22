module

public import ANNS.ChapterIII.KodairaShift

/-! # ANNS III.2.136. Monotone convergence from decreasing smooth local weights -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace LineWeights

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096



open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
variable {v : X → ℝ} (a : A.RealCOn ∞ v univ)


variable {u : X → ℝ} (c : A.RealCOn ∞ u univ)

theorem shift_ratio (x : X) :
    (shift h a).ratio (shift h c) x = Real.exp (v x - u x) := by
  apply mul_left_cancel₀ (h.ratio_pos (shift h a) x).ne'
  rw [ratio_mul,ratio_shift,ratio_shift,← Real.exp_add]
  congr 1
  ring

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {w : ℕ → X → ℝ} (hw : ∀ i,A.RealCOn ∞ (w i) univ)
    (hi : ∀ d : P.Display,LocallyIntegrableOn (u ∘ d.e.symm) d.domain volume)

theorem antitone_convergence (hm : Antitone w)
    (hl : ∀ᵐ x ∂dV g,Tendsto (fun i => w i x) atTop (𝓝 (u x))) :
    IncreasesTo g (fun i => shift h (hw i)) (singular h u hi) := by
  constructor
  · intro i j hij x
    rw [shift_ratio,Real.exp_le_one_iff]
    exact sub_nonpos.mpr (hm hij x)
  filter_upwards [hl] with x hx
  have he : bundleWeight (shift h (hw 0)) (singular h u hi) x = Real.exp (w 0 x - u x) := by
    simp only [bundleWeight,SingularMetric.rebase,singular,Pi.sub_apply,shift_psi,neg_sub]
  rw [he]
  simp only [shift_ratio]
  exact (tendsto_const_nhds.sub hx).rexp

end LineWeights

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
