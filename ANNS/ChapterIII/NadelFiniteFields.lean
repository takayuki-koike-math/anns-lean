module

public import ANNS.ChapterIII.NadelMassSub

/-! # ANNS III.2.135. Local weighted fields, scalar multiplication and finite sums -/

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


structure FiniteFieldMass (s : P.SingularMetric) (f : ∀ x,Fibre g h p q x) : Prop where
  meas : MeasurableCoefficients g h f
  loc : LocallyIntegrable (fieldMass g h s f) (dV g)

variable {g h}

namespace FiniteFieldMass

theorem sub (hf : FiniteFieldMass g h s f) (hw : FiniteFieldMass g h s w')
    (ha : IncreasesTo g a s) : FiniteFieldMass g h s (f-w') :=
  ⟨measurable_sub g h hf.meas hw.meas,local_mass_sub g h ha hf.meas hw.meas hf.loc hw.loc⟩

omit [T2Space X] in
theorem zero (g : Fundamental.Metric b) (h : P.Metric) (s : P.SingularMetric) (p q : ℕ) :
    FiniteFieldMass g h s (0 : ∀ x,Fibre g h p q x) :=
  ⟨measurable_zero g h _ _,mass_zero g h s _ _⟩

theorem smul (hf : FiniteFieldMass g h s f) {c : X → ℂ} (hc : Continuous c) :
    FiniteFieldMass g h s (fun y => c y • f y) := by
  constructor
  · intro d i
    have he : fieldCoeff g h d (fun y => c y • f y) i =
        (c ∘ d.val.e.symm) * fieldCoeff g h d f i := by
      funext z
      by_cases hz : z ∈ d.val.domain <;> simp [fieldCoeff,hz]
    rw [he]
    exact (((hc.comp_continuousOn d.val.e.continuousOn_symm).mono
      (show (d.val.domain : Set _) ⊆ d.val.e.target from inter_subset_left)).aemeasurable
        d.val.domain.isOpen.measurableSet).mul (hf.meas d i)
  · let := A.locallyCompact
    rw [show fieldMass g h s (fun y => c y • f y) =
        (fun y => ‖c y‖ ^ 2 * fieldMass g h s f y) by
      funext y; rw [fieldMass,norm_smul,mul_pow,fieldMass,mul_left_comm]]
    exact hf.loc.continuous_mul (hc.norm.pow 2)

theorem add (hf : FiniteFieldMass g h s f) (hw : FiniteFieldMass g h s w')
    (ha : IncreasesTo g a s) : FiniteFieldMass g h s (f+w') := by
  have hn : FiniteFieldMass g h s (-w') := by
    change FiniteFieldMass g h s (fun x => -w' x)
    simpa only [neg_one_smul] using hw.smul (continuous_const (y := (-1 : ℂ)))
  simpa only [sub_neg_eq_add] using hf.sub hn ha

theorem sum {ι : Type} [Fintype ι] (ha : IncreasesTo g a s) {F : ι → ∀ x,Fibre g h p q x}
    (hF : ∀ i,FiniteFieldMass g h s (F i)) : FiniteFieldMass g h s (∑ i,F i) := by
  classical
  suffices ∀ l : Finset ι, FiniteFieldMass g h s (∑ i ∈ l,F i) from this Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _ _ _ _
  | @insert i l hi ih => rw [Finset.sum_insert hi]; exact (hF i).add ih ha

theorem regular (hf : FiniteFieldMass g h s f) (ha : IncreasesTo g a s) :
    RegularCoefficients g h f := regular_locally g h ha hf.meas hf.loc

end FiniteFieldMass


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
