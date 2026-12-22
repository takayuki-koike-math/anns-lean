module

public import ANNS.ChapterIII.NadelCoefficientBound

/-! # ANNS III.2.135. Coordinate description of the local weighted condition -/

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


omit [T2Space X] in
theorem finite_coefficient (hf : FiniteFieldMass g h s f) (hx : x ∈ d.base)
    (i : Slot d.dim 1 p q) :
    IntegrableAtFilter (ScalarMass h s
        (liftCoeff d (fieldCoeff g h ⟨d,le_top⟩ f i))) (𝓝 x) (dV g) := by
  obtain ⟨C,hC⟩ := local_bound g h hx p q
  obtain ⟨K,hK,hi⟩ := hf.loc x
  obtain ⟨R,hR,ho,hr⟩ := mem_nhds_iff.mp (show {y | ∀ (f : ∀ x,Fibre g h p q x)
    (i : Slot d.dim 1 p q), ‖liftCoeff d (fieldCoeff g h ⟨d,le_top⟩ f i) y‖ ^ 2 ≤
    C * ‖f y‖ ^ 2} ∈ 𝓝 x from hC)
  refine ⟨R ∩ K,inter_mem (ho.mem_nhds hr) hK,?_⟩
  apply ((hi.mono_set inter_subset_right).const_mul C).mono'
    (scalar_measurable g h s (lift_measurable g (hf.meas ⟨d,le_top⟩ i))).restrict
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
    (ae_restrict_mem ho.measurableSet)] with y hy
  rw [ScalarMass,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (bundleWeight_pos h s _).le (sq_nonneg _)),fieldMass,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hR hy f i) (bundleWeight_pos h s _).le

def ChartMass (s : P.SingularMetric) (d : P.Display) (F : H d.dim → ℂ) : Prop :=
  LocallyIntegrableOn F d.domain MeasureTheory.volume ∧
    ∀ z ∈ d.domain, Near MeasureTheory.volume
      ((fun y => (s.weight d y : EReal)) ∘ d.e.symm) F z

def Framed (s : P.SingularMetric) (d : P.Display) (p q : ℕ)
    (v : DistributionColumn d.domain 1) : Prop :=
  ∀ i : Slot d.dim 1 p q, ∃ F, ChartMass s d F ∧ readCoeff i.2.1 i.2.2 (v i.1) =
    regular MeasureTheory.volume d.domain F

theorem frame_of_represents (ha : IncreasesTo g a s) (hf : FiniteFieldMass g h s f)
    {T : P.CurrentForm U p q} (ht : Describes g h T f)
    (d : P.Display) (hd : d.base ≤ U) : Framed s d p q (T.val ⟨d,hd⟩) := by
  intro i
  let F := fieldCoeff g h ⟨d,le_top⟩ f i
  refine ⟨F,⟨(hf.regular ha).localL1 ⟨d,le_top⟩ i,?_⟩,ht d hd i⟩
  intro z hz
  have hm := lift_measurable g (d := d) (F := F) (hf.meas ⟨d,le_top⟩ i)
  have hn := (scalar_in_chart (d := d) g h s hm (d.from_domain hz)).mpr
    (finite_coefficient (d := d) g h hf (d.from_domain hz) i)
  rw [d.e.right_inv hz.1] at hn
  exact Near.congr (g := F) hn ((d.domain.isOpen.eventually_mem hz).mono fun _ hy => lift_at d F hy)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
