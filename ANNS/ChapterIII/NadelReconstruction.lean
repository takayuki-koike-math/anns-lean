module

public import ANNS.ChapterIII.NadelTestProduct

/-! # ANNS III.2.135. Realizing a column with weighted coefficients as a measurable field -/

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


variable {w' : ∀ x,Fibre g h p q x}
open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


variable {F : H d.dim → ℂ}

omit [T2Space X] in
theorem lift_aem (hF : ChartMass s d F) :
    AEMeasurable (liftCoeff d F) (dV g) :=
  lift_measurable g hF.1.aestronglyMeasurable.aemeasurable

omit [T2Space X] in
theorem lift_scalar (hF : ChartMass s d F) (hx : x ∈ d.base) :
    IntegrableAtFilter (ScalarMass h s (liftCoeff d F)) (𝓝 x) (dV g) := by
  apply (scalar_in_chart (d := d) g h s (lift_aem g hF) hx).mp
  exact (hF.2 _ (d.to_domain hx)).congr
    ((d.domain.isOpen.eventually_mem (d.to_domain hx)).mono fun _ hy => (lift_at d F hy).symm)

variable (d : P.Display) (c : Cut (⟨d,le_top⟩ : P.Inside ⊤))
    (L : Slot d.dim 1 p q → H d.dim → ℂ)

def reconstructed : ∀ x,Fibre g h p q x :=
  ∑ i, fun y => liftCoeff d (L i) y • atFibre g h p q y (c.test i)

theorem reconstructed_finite (ha : IncreasesTo g a s) (hL : ∀ i, ChartMass s d (L i)) :
    FiniteFieldMass g h s (reconstructed g h d c L) := by
  apply FiniteFieldMass.sum ha
  intro i
  exact scalar_times_test g h (isClosed_tsupport _) (c.test_supported i)
    (lift_aem g (hL i)) (fun _ hy => lift_scalar g h (hL i) (c.within_base hy))

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem reconstructed_coefficient (z : d.domain) (i : Slot d.dim 1 p q) :
    fieldCoeff g h ⟨d,le_top⟩ (reconstructed g h d c L) i z =
      (c.val (d.e.symm z) : ℂ) * L i z := by
  let e : P.Inside ⊤ := ⟨d,le_top⟩
  rw [fieldCoeff_in g h e _ i z,reconstructed,Finset.sum_apply,map_sum]
  have he (j : Slot d.dim 1 p q) : coefficientAt g h e i z
      (liftCoeff d (L j) (d.e.symm z) • atFibre g h p q (d.e.symm z) (c.test j)) =
      if i = j then (c.val (d.e.symm z) : ℂ) * L i z else 0 := by
    rw [map_smul,coefficientAt_apply,Cut.test_values,map_smul,coord_unit,
      lift_at _ _ z.property]
    by_cases hh : i = j
    · subst j
      simp [mul_comm]
    simp [hh]
  refine (Finset.sum_congr rfl fun j _ => he j).trans ?_
  simp


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
