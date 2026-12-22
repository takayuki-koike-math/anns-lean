module

public import ANNS.ChapterIII.NadelFieldUnique
public import ANNS.ChapterIII.CurrentFormGluing

/-! # ANNS III.2.135. Gluing almost-everywhere compatible local fields -/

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


variable {ι : Type} [Countable ι] (W : ι → Opens X)
    (cover : ∀ x, ∃ i, x ∈ W i)
    (fields : ι → ∀ x,Fibre g h p q x) {w' : ∀ x,Fibre g h p q x}

include cover in
omit [T2Space X] in
theorem paste_fields (he : ∀ i j,∀ᵐ x ∂(dV g).restrict ((W i ⊓ W j : Opens X) : Set X),
    fields i x = fields j x) :
    ∃ f : ∀ x,Fibre g h p q x, ∀ i,∀ᵐ x ∂(dV g).restrict (W i : Set X),f x = fields i x := by
  choose I hI using cover
  refine ⟨fun x => fields (I x) x,fun i => ?_⟩
  rw [ae_restrict_iff' (W i).isOpen.measurableSet]
  have h (j) := (ae_restrict_iff' (W j ⊓ W i : Opens X).isOpen.measurableSet).mp (he j i)
  filter_upwards [ae_all_iff.mpr h] with x hx hm
  exact hx (I x) ⟨hI x,hm⟩

omit [T2Space X] in
theorem same_inside (he : ∀ᵐ x ∂(dV g).restrict (U : Set X),f x = w' x)
    (d : P.Inside ⊤) (i : Slot d.val.dim 1 p q) :
    fieldCoeff g h d f i =ᵐ[MeasureTheory.volume.restrict
      ((d.val.domain : Set _) ∩ d.val.e.symm ⁻¹' (U : Set X))] fieldCoeff g h d w' i := by
  have h := ae_in_display g d.val ((ae_restrict_iff' U.isOpen.measurableSet).mp he)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left h,
    ae_restrict_mem (show MeasurableSet ((d.val.domain : Set _) ∩ d.val.e.symm ⁻¹' (U : Set X))
      from ((d.val.e.continuousOn_symm.mono
        (show (d.val.domain : Set _) ⊆ d.val.e.target from fun _ hx => hx.1)).isOpen_inter_preimage
          d.val.domain.isOpen U.isOpen).measurableSet)] with z hz hz'
  simp [fieldCoeff,hz hz'.2]

include cover in
omit [T2Space X] in
theorem measurable_paste
    (he : ∀ i,∀ᵐ x ∂(dV g).restrict (W i : Set X),f x = fields i x)
    (hf : ∀ i,MeasurableCoefficients g h (fields i)) :
    MeasurableCoefficients g h f := by
  intro d i
  let T := fun j => (d.val.domain : Set _) ∩ d.val.e.symm ⁻¹' (W j : Set X)
  have ht : (⋃ j,T j) = (d.val.domain : Set _) := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) (fun z hz => ?_)
    obtain ⟨j,hj⟩ := cover (d.val.e.symm z)
    exact mem_iUnion.mpr ⟨j,hz,hj⟩
  rw [← ht]
  exact AEMeasurable.iUnion fun j =>
    ((hf j d i).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).congr
      (same_inside g h (he j) d i).symm


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
