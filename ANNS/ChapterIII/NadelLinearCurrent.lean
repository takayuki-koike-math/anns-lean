module

public import ANNS.ChapterIII.NadelFiniteFields

/-! # ANNS III.2.135. Additive and linear operations on weighted current representatives -/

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


variable {T T' : P.CurrentForm U p q}

omit [T2Space X] in
theorem describes_iff (hf : RegularCoefficients g h f) : Describes g h T f ↔
    ∀ (d : P.Display) (hd : d.base ≤ U) (i : Slot d.dim 1 p q),
      MeasureCoefficients.Represents d.domain MeasureTheory.volume
        ⇑(readCoeff (M := Current d.domain) i.2.1 i.2.2 (T.val ⟨d,hd⟩ i.1)) (fieldCoeff g h ⟨d,le_top⟩ f i) := by
  constructor
  · intro ht d hd i
    rw [ht d hd i]
    exact ⟨hf.localL1 ⟨d,le_top⟩ i,hf.apply g h ⟨d,le_top⟩ i⟩
  · intro ht d hd i
    apply ContinuousLinearMap.ext
    intro ψ
    exact ((ht d hd i).test ψ).trans (hf.apply g h ⟨d,le_top⟩ i ψ).symm

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem coeff_add (d : P.Inside ⊤) (i : Slot d.val.dim 1 p q) :
    fieldCoeff g h d (f+w') i = fieldCoeff g h d f i + fieldCoeff g h d w' i := by
  funext z
  by_cases hz : z ∈ d.val.domain <;> simp [fieldCoeff,hz]

variable (ha : IncreasesTo g a s)
include ha

theorem describes_add (hf : FiniteFieldMass g h s f) (hw : FiniteFieldMass g h s w')
    (ht : Describes g h T f) (ht' : Describes g h T' w') :
    Describes g h (T+T') (f+w') := by
  apply (describes_iff g h ((hf.add hw ha).regular ha)).mpr
  intro d hd i
  rw [coeff_add]
  change MeasureCoefficients.Represents d.domain MeasureTheory.volume ⇑(readCoeff (M := Current d.domain) i.2.1 i.2.2
    (T.val ⟨d,hd⟩ i.1 + T'.val ⟨d,hd⟩ i.1)) _
  rw [map_add]
  exact ((describes_iff g h (hf.regular ha)).mp ht d hd i).add
    ((describes_iff g h (hw.regular ha)).mp ht' d hd i)

theorem describes_smul (hf : FiniteFieldMass g h s f)
    (ht : Describes g h T f) (c : ℂ) :
    Describes g h (c • T) (fun y => c • f y) := by
  apply (describes_iff g h ((hf.smul (continuous_const (y := c))).regular ha)).mpr
  intro d hd i
  have he : fieldCoeff g h ⟨d,le_top⟩ (fun y => c • f y) i =
      c • fieldCoeff g h ⟨d,le_top⟩ f i := by
    funext z
    by_cases hz : z ∈ d.domain <;> simp [fieldCoeff,hz]
  rw [he]
  change MeasureCoefficients.Represents d.domain MeasureTheory.volume ⇑(readCoeff (M := Current d.domain) i.2.1 i.2.2 (c • T.val ⟨d,hd⟩ i.1)) _
  rw [map_smul]
  exact ((describes_iff g h (hf.regular ha)).mp ht d hd i).smul c


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
