module

public import ANNS.ChapterIII.NadelWeakGraph

/-! # ANNS III.2.135. Representing two locally square-integrable fields in a single global Hilbert space -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


omit [T2Space X] in
theorem damp_increases (a' : Damping A v) (ha : IncreasesTo g a s) :
    IncreasesTo g (fun i => dampMetric (a i) a') (twist a' s) := by
  constructor
  · intro i j hij x
    rw [damp_ratio]
    exact ha.mono hij x
  · filter_upwards [ha.limit] with x hx
    simp only [damp_ratio,damp_limit]
    exact hx

variable {f' : ∀ x,Fibre g h p (q+1) x}
    (hφ : Fundamental.Metric.PshExhaustion A φ) (ha : IncreasesTo g a s)
    (hf : MeasurableCoefficients g h f) (hf' : MeasurableCoefficients g h f')
    (hm : LocallyIntegrable (fieldMass g h s f) (dV g))
    (hm' : LocallyIntegrable (fieldMass g h s f') (dV g))

include hφ ha hf hf' hm hm'

theorem realize_pair : ∃ (k : P.Metric) (u : L2Forms g k p q) (y : L2Forms g k p (q+1)),
    Represents g k u (transferField g h k f) ∧
      Represents g k y (transferField g h k f') := by
  obtain ⟨c,hc⟩ := hφ.shift
  let ρ := fun x => φ x+c
  have hk (y : ℝ) : IsCompact (closure {x | ρ x < y}) := by
    simpa only [ρ,lt_sub_iff_add_lt] using hφ.compact (y-c)
  obtain ⟨χ,d,h₁,h₂⟩ := both (ρ := ρ) (hφ.continuous.add continuous_const) hk hc hm hm'
  have hd := damp_increases g (damp hφ d c) ha
  obtain ⟨u,hu,_⟩ := realize_current g h hd hf (by
    simp only [funext (twist_mass g h (damp hφ d c) s f)]
    exact h₁)
  obtain ⟨y,hy,_⟩ := realize_current g h hd hf' (by
    simp only [funext (twist_mass g h (damp hφ d c) s f')]
    exact h₂)
  exact ⟨_,u,y,hu,hy⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
