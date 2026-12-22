module

public import ANNS.ChapterIII.IntegrableDisplayEnergy

/-! # ANNS III.2.113. Each coefficient of an L² section is locally square integrable and defines a distribution -/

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
    {u : L2Forms g h p q} {f : ∀ x,Fibre g h p q x} (hu : Represents g h u f)
    (i : Slot a.val.dim r p q)

include hu in
theorem Represents.coefficient_L2 {S : Set (H a.val.dim)}
    (hs : IsCompact S) (he : S ⊆ a.val.domain) :
    MemLp (fieldCoeff g h a f i) 2 (MeasureTheory.volume.restrict S) := by
  obtain ⟨C,_,hC⟩ := field_coeff_bound g h a p q hs he
  have hv := ((hu.coefficients g h a i).mono_measure (Measure.restrict_mono he le_rfl)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hv]
  have hi := (energy_in_chart g a (hu.square g h).1).mono_set he
  apply (hi.const_mul C).mono' (hv.norm.pow 2)
  filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact hC z hz f i

include hu in
theorem Represents.coefficient_L1 :
    LocallyIntegrableOn (fieldCoeff g h a f i) a.val.domain MeasureTheory.volume := by
  rw [locallyIntegrableOn_iff a.val.domain.isOpen.isLocallyClosed]
  intro S he hs
  have : IsFiniteMeasure (MeasureTheory.volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hs.measure_lt_top⟩
  exact (hu.coefficient_L2 g h a i hs he).integrable (by norm_num)

def coeffDistribution (f : ∀ x,Fibre g h p q x) (i : Slot a.val.dim r p q) :
    Current a.val.domain :=
  regular MeasureTheory.volume a.val.domain (fieldCoeff g h a f i)

include hu in
theorem Represents.coeffDistribution_apply (ψ : Test a.val.domain) :
    coeffDistribution g h a f i ψ = ∫ z,fieldCoeff g h a f i z * ψ z :=
  regular_apply MeasureTheory.volume (hu.coefficient_L1 g h a i) ψ

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
