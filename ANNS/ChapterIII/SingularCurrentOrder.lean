module

public import ANNS.ChapterIII.VariableTraceOrder
public import ANNS.ChapterIII.PointwiseErrorCharge
public import ANNS.ChapterIII.SingularBackground

/-! # ANNS III.2.113. The inequality iΘ ≥ εω in the sense of currents in all bundle charts -/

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

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

open Plurisubharmonic Plurisubharmonic.Representation

variable {ε : X → ℝ} {s t : P.SingularMetric}

def lowerMatrix (ε : X → ℝ) (a : P.Display) (z : H a.dim) : OneOne.Mat a.dim :=
  (ε (a.e.symm z) : ℂ) • (a.baseMetric g).m z

def lowerTrace (ε : X → ℝ) (a : P.Display) (v z : H a.dim) : ℝ :=
  (OneOne.h (lowerMatrix g ε a z) v v).re

def SingularLower (s : P.SingularMetric) (ε : X → ℝ) : Prop :=
  ∀ a : P.Display,TraceLower a.domain (s.weight a ∘ a.e.symm) (lowerTrace g ε a)

theorem lowerMatrix_pos (hε : ∀ x,0 ≤ ε x) (a : P.Display) {z : H a.dim} (hz : z ∈ a.domain) :
    (lowerMatrix g ε a z).PosSemidef :=
  ((a.baseMetric g).pos z hz).posSemidef.smul (show (0:ℂ) ≤ (ε (a.e.symm z) : ℂ) from Complex.nonneg_iff.mpr ⟨hε _,rfl⟩)

theorem lowerTrace_continuous (hc : Continuous ε) (a : P.Display) (v : H a.dim) :
    ContinuousOn (lowerTrace g ε a v) a.domain := by
  intro z hz
  have ht : ContinuousAt (ε ∘ a.e.symm) z :=
    hc.continuousAt.comp (a.e.continuousOn_symm.continuousAt (a.e.open_target.mem_nhds hz.1))
  have hm : ContinuousAt (a.baseMetric g).m z := by
    exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      ((a.baseMetric g).smooth z hz i j).continuousAt
  have hh : Continuous (fun M : OneOne.Mat a.dim ↦ (OneOne.h M v v).re) := by
    simp only [h_matrix, dotProduct, Matrix.mulVec]
    fun_prop
  exact (hh.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp ht).smul
    hm)).continuousWithinAt

theorem SingularLower.semipositive (hs : SingularLower g s ε) (hε : ∀ x,0 ≤ ε x) :
    s.Semipositive := fun a ↦ (hs a).nonnegative fun v _ hz ↦
  (Complex.le_def.mp (h_semidef (lowerMatrix_pos g hε a hz) v)).1

theorem SingularLower.congr (hs : SingularLower g s ε) (he : s.Equivalent t) :
    SingularLower g t ε := by
  intro a v ψ hn
  refine (hs a v ψ hn).trans_eq (integral_congr_ae ?_)
  filter_upwards [(ae_restrict_iff' a.domain.isOpen.measurableSet).mp (he a)] with z hz
  by_cases hc : z ∈ a.domain
  · rw [hz hc]
  have ht : z ∉ tsupport (traceDir v ψ) :=
    fun h ↦ hc (ψ.tsupport_subset (trace_support v ψ.contDiff h))
  rw [image_eq_zero_of_notMem_tsupport ht,mul_zero,mul_zero]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
