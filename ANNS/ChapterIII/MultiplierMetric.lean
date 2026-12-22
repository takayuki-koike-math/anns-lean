module

public import ANNS.ChapterIII.GlobalSingularWeight
public import ANNS.ChapterIII.MultiplierShift
public import ANNS.ChapterIII.MultiplierVolume

/-! # ANNS III.2.133. The intrinsic ideal of a singular line metric, read in any frame -/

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


namespace SingularMetric
open MeasureTheory HodgeVolume Multiplier
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable (s : P.SingularMetric) (a : P.Display)

def extended (s : P.SingularMetric) (x : X) : EReal := s.correction x

theorem admissible : Admissible (dV g) s.extended := by
  have he : (fun x ↦ EReal.exp (-s.extended x)) =
      (fun x ↦ ENNReal.ofReal (Real.exp (-s.correction x))) := by
    funext x
    rw [extended,← EReal.coe_neg,EReal.exp_coe]
  unfold Admissible
  rw [he]
  exact (Real.continuous_exp.measurable.comp_aemeasurable
    (Hodge.correction_measurable g s).neg).ennreal_ofReal

def multiplier : DefiningIdeal A.object := Multiplier.ideal A (admissible g s)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem reference_continuous (hx : x ∈ a.base) : ContinuousAt (s.reference.weight a) x := by
  have ht := (s.reference.smooth_weight a).continuousOn.continuousAt
    (a.domain.isOpen.mem_nhds (a.to_domain hx))
  apply (ht.comp (a.e.continuousAt (a.source hx))).congr_of_eventuallyEq
  filter_upwards [a.e.eventually_left_inverse (a.source hx)] with y hy
  exact congrArg (s.reference.weight a) hy.symm

theorem multiplier_germ (hx : x ∈ a.base) (hu : x ∈ U) (f : A.Ring U) :
    A.object.space.presheaf.germ U x hu f ∈ (s.multiplier g).atPoint x ↔
    Near (dV g) (fun y ↦ (s.weight a y : EReal)) (Atlas.extend f) x := by
  rw [multiplier,at_germ]
  apply Iff.symm
  apply shift_continuous (s.reference_continuous a hx)
  exact Eventually.of_forall fun y ↦ EReal.coe_add _ _

theorem multiplier_metric_independent (g' : Fundamental.Metric b) :
    s.multiplier g = s.multiplier g' :=
  Multiplier.independent g g' (s.admissible g) (s.admissible g')

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
