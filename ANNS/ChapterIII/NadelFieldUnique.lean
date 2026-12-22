module

public import ANNS.ChapterIII.NadelGlobalCurrent
public import ANNS.ChapterIII.DensitiesLinear

/-! # ANNS III.2.135. Uniqueness of field representatives in an arbitrary open set -/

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


variable {w' : ∀ x,Fibre g h p q x} {T : P.CurrentForm U p q}

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem fibre_ext (d : P.Inside ⊤) (z : d.val.domain)
    {u v : Fibre g h p q (d.val.e.symm z)}
    (he : ∀ i : Slot d.val.dim 1 p q,coefficientAt g h d i z u = coefficientAt g h d i z v) :
    u = v := by
  obtain ⟨u,rfl⟩ := atFibre_onto g h p q _ u
  obtain ⟨v,rfl⟩ := atFibre_onto g h p q _ v
  have hr : readAt p q d z u = readAt p q d z v := by
    simp only [coefficientAt_apply] at he
    exact (expand_test d z u).symm.trans
      ((congrArg vector (funext he)).trans (expand_test d z v))
  rwa [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,atFibre_ker,LinearMap.mem_ker,
    map_sub,sub_eq_zero]

omit [T2Space X] in
theorem describes_on_display (hf : RegularCoefficients g h f) (hw : RegularCoefficients g h w')
    (ht : Describes g h T f) (ht' : Describes g h T w') (d : P.Display) (hd : d.base ≤ U) :
    ∀ᵐ x ∂(dV g).restrict (d.base : Set X), f x = w' x := by
  let a : P.Inside ⊤ := ⟨d,le_top⟩
  have he (i : Slot d.dim 1 p q) : fieldCoeff g h a f i
      =ᵐ[MeasureTheory.volume.restrict (d.domain : Set _)] fieldCoeff g h a w' i := by
    let v := readCoeff i.2.1 i.2.2 (T.val ⟨d,hd⟩ i.1)
    have h₀ : MeasureCoefficients.Represents d.domain MeasureTheory.volume v
        (fieldCoeff g h a f i) := by
      rw [show v = _ from ht d hd i]
      exact ⟨hf.localL1 a i,hf.apply g h a i⟩
    apply h₀.unique
    rw [show v = _ from ht' d hd i]
    exact ⟨hw.localL1 a i,hw.apply g h a i⟩
  apply display_ae g d
  filter_upwards [ae_restrict_mem d.domain.isOpen.measurableSet,ae_all_iff.mpr he] with z hz h'
  exact fibre_ext g h a ⟨z,hz⟩ fun i =>
    (fieldCoeff_in g h a f i ⟨z,hz⟩).symm.trans
      ((h' i).trans (fieldCoeff_in g h a w' i ⟨z,hz⟩))

omit [T2Space X] in
theorem describes_unique (hf : RegularCoefficients g h f) (hw : RegularCoefficients g h w')
    (ht : Describes g h T f) (ht' : Describes g h T w') :
    ∀ᵐ x ∂(dV g).restrict (U : Set X), f x = w' x := by
  let := b.charted
  have := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  obtain ⟨I,hI,hc⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set X)).elim_countable_subcover
    (fun d : P.Inside U => (d.val.base : Set X)) (fun d => d.val.base.isOpen)
    (fun _ hx => mem_iUnion.mpr (inside P hx))
  apply ae_restrict_of_ae_restrict_of_subset hc
  exact (ae_restrict_biUnion_iff (μ := dV g) (fun d : P.Inside U => (d.val.base : Set X)) hI (fun x => f x = w' x)).mpr
    fun d _ => describes_on_display g h hf hw ht ht' d.val d.property


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
