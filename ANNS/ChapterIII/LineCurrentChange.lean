module

public import ANNS.ChapterIII.TestedCurrent
public import ANNS.ChapterIII.MetricRatioTest
public import ANNS.ChapterIII.LineFibreChange

/-! # ANNS III.2.113. The same measurable current in different smooth reference metrics -/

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


open L2Existence
open scoped LinearPMap

def transferField (f : ∀ x,Fibre g h p q x) : ∀ x,Fibre g k p q x :=
  fun x ↦ lineFibre g h k p q x (f x)

theorem transferField_back (f : ∀ x,Fibre g h p q x) :
    transferField g k h (transferField g h k f) = f := by
  funext x
  rw [transferField,transferField,lineFibre_trans]
  obtain ⟨v,hv⟩ := atFibre_onto g h p q x (f x)
  rw [← hv,lineFibre_apply]

theorem transferField_coeff (f : ∀ x,Fibre g h p q x) (a : P.Inside ⊤)
    (i : DisplayProbe.Slot a.val.dim 1 p q) :
    fieldCoeff g k a (transferField g h k f) i = fieldCoeff g h a f i := by
  funext z
  by_cases hz : z ∈ a.val.domain
  · let y : a.val.domain := ⟨z,hz⟩
    have he (u : Fibre g h p q (a.val.e.symm y)) :
        coefficientAt g k a i y (lineFibre g h k p q (a.val.e.symm y) u) =
          coefficientAt g h a i y u := by
      obtain ⟨v,rfl⟩ := atFibre_onto g h p q _ u
      rw [lineFibre_apply,coefficientAt_apply,coefficientAt_apply]
    exact (fieldCoeff_in g k a _ i y).trans ((he _).trans (fieldCoeff_in g h a f i y).symm)
  simp only [fieldCoeff,dite_eq_right hz]

theorem transferField_measurable {f : ∀ x,Fibre g h p q x} (hf : MeasurableCoefficients g h f) :
    MeasurableCoefficients g k (transferField g h k f) := by
  intro a i
  rw [transferField_coeff]
  exact hf a i

theorem transferField_tested (f : ∀ x,Fibre g h p q x) (v : Tests P p q) :
    tested g k (transferField g h k f) (ratioTest h k v) = tested g h f v := by
  funext x
  rw [tested,tested,transferField]
  obtain ⟨u,hu⟩ := atFibre_onto g h p q x (f x)
  rw [← hu,lineFibre_apply,atFibre_inner,atFibre_inner,point_symm,point_symm g h,ratioTest,
    scalarTest_val,point_multiple,point_scale g k h]

theorem bundleWeight_change (s : P.SingularMetric) (x : X) :
    bundleWeight k s x * h.ratio k x = bundleWeight h s x := by
  obtain ⟨a,ha⟩ := P.displays_cover x
  have he := (s.rebase_weight a k ha).trans (s.rebase_weight a h ha).symm
  change (s.rebase k).correction x + k.weight a x =
    (s.rebase h).correction x + h.weight a x at he
  rw [bundleWeight,bundleWeight,← h.exp_psi k,h.psi_apply k a ha,← Real.exp_add]
  congr 1
  linarith

def fieldMass (s : P.SingularMetric) (f : ∀ x,Fibre g h p q x) (x : X) : ℝ :=
  bundleWeight h s x * ‖f x‖ ^ 2

theorem transferField_mass (s : P.SingularMetric) (f : ∀ x,Fibre g h p q x) :
    fieldMass g k s (transferField g h k f) = fieldMass g h s f := by
  funext x
  rw [fieldMass,transferField,lineFibre_norm,← mul_assoc,bundleWeight_change,fieldMass]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
