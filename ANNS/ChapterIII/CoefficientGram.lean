module

public import ANNS.ChapterIII.MeasurableFibreSection

/-! # ANNS III.2.113. Recover a section tested against a smooth form from its measurable coefficients -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

variable (a : P.Inside ⊤)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem fibre_gram (v : Tests P p q) (z : a.val.domain)
    (y : Fibre g h p q (a.val.e.symm z)) :
    ⟪y,atFibre g h p q (a.val.e.symm z) v⟫_ℂ =
      ∑ i : Slot a.val.dim r p q,coord i (coordinatesAt a z v) *
        ∑ j : Slot a.val.dim r p q,conj (coefficientAt g h a j z y) *
          entry g h a z (unit i) (unit j) := by
  obtain ⟨w,rfl⟩ := atFibre_onto g h p q _ y
  simp only [coefficientAt_apply,coordinates_values,atFibre_inner,entry_point g h _ _ a z]
  conv_lhs =>
    rw [← expand_test a z v,entry_vector]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·)
    ((congrArg (entry g h a z (unit i)) (expand_test a z w).symm).trans
      (entry_vector' g h a z _ _))

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem pairing_chart_measurable {f : ∀ x,Fibre g h p q x}
    (hf : MeasurableCoefficients g h f) (v : Tests P p q) :
    AEMeasurable ((fun x ↦ ⟪f x,atFibre g h p q x v⟫_ℂ) ∘ a.val.e.symm)
      (MeasureTheory.volume.restrict (a.val.domain : Set _)) := by
  have hs := a.val.domain.isOpen.measurableSet
  have he (i : Slot a.val.dim r p q) :=
    (coordinate_smooth a v i).continuousOn.aemeasurable (μ := MeasureTheory.volume) hs
  have hi (i j : Slot a.val.dim r p q) :=
    (entry_smooth g h a (unit i) (unit j)).continuousOn.aemeasurable
      (μ := MeasureTheory.volume) hs
  have hm := Finset.aemeasurable_fun_sum Finset.univ (fun i _ ↦ (he i).mul
    (Finset.aemeasurable_fun_sum Finset.univ (fun j _ ↦
      (Complex.continuous_conj.measurable.comp_aemeasurable (hf a j)).mul (hi i j))))
  apply hm.congr
  filter_upwards [ae_restrict_mem hs] with z hz
  let y : a.val.domain := ⟨z,hz⟩
  have he (j : Slot a.val.dim r p q) : fieldCoeff g h a f j z =
      coefficientAt g h a j y (f (a.val.e.symm y)) := fieldCoeff_in g h a f j y
  simp only [Pi.mul_apply,Function.comp_apply,he]
  exact
    (fibre_gram g h a v y (f (a.val.e.symm y))).symm

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
