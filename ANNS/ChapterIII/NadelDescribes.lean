module

public import ANNS.ChapterIII.NadelPairRealize

/-! # ANNS III.2.135. Identification of fields with currents in all bundle charts -/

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


/-- Coefficients of a current on U. The representing field is only read
    inside U, so extension by zero across an open boundary is allowed. -/
def Describes (T : P.CurrentForm U p q) (f : ∀ x,Fibre g h p q x) : Prop :=
  ∀ (d : P.Display) (hd : d.base ≤ U) (i : Slot d.dim 1 p q),
    readCoeff i.2.1 i.2.2 (T.val ⟨d,hd⟩ i.1) = coeffDistribution g h ⟨d,le_top⟩ f i

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem describes_ext {v u : P.CurrentForm U p q} (hv : Describes g h v f)
    (hu : Describes g h u f) : v = u := by
  apply CurrentForm.ext
  intro d hd i
  refine congrArg Subtype.val ((coefficientEquiv (Current d.domain) d.dim p q).injective
    (a₁ := ⟨_,v.degree d hd i⟩) (a₂ := ⟨_,u.degree d hd i⟩) ?_)
  funext J K
  exact (hv d hd (i,J,K)).trans (hu d hd (i,J,K)).symm

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem describes_restrict {v : P.CurrentForm U p q} (hv : Describes g h v f) (e : T ≤ U) :
    Describes g h (P.restrictCurrent p q e v) f :=
  fun d de i => hv d (de.trans e) i

theorem describes_rep {u : L2Forms g k p q}
    (hu : Represents g k u (transferField g h k f)) :
    Describes g h (asDistribution g k p q u) f := by
  intro d hd i
  change readCoeff i.2.1 i.2.2 (l2Column g k ⟨d,hd⟩ u i.1) = _
  rw [l2Column,Bidegree.read_write,coordinateDistr_apply g k _ _ hu]
  simp only [coeffDistribution,transferField_coeff]

variable {f' : ∀ x,Fibre g h p (q+1) x}
    (hφ : Fundamental.Metric.PshExhaustion A φ) (ha : IncreasesTo g a s)
    (hf : MeasurableCoefficients g h f) (hf' : MeasurableCoefficients g h f')
    (hm : LocallyIntegrable (fieldMass g h s f) (dV g))
    (hm' : LocallyIntegrable (fieldMass g h s f') (dV g))

include hφ ha hf hf' hm hm'

theorem weak_describes (hd : WeakDerivative g h f f') :
    ∃ T : P.CurrentForm ⊤ p q, Describes g h T f ∧
      Describes g h (P.currentDbar ⊤ p q T) f' := by
  obtain ⟨k,u,y,hu,hy⟩ := realize_pair g h hφ ha hf hf' hm hm'
  refine ⟨_,describes_rep g h k hu,?_⟩
  rw [graph_current g k ((weakDerivative_iff g k hu hy).mp (hd.transfer g h k))]
  exact describes_rep g h k hy


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
