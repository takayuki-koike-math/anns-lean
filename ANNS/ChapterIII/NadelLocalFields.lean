module

public import ANNS.ChapterIII.NadelTruncate

/-! # ANNS III.2.135. Local weighted mass gives ordinary locally square-integrable coefficients -/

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


omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem atFibre_off {x : X} {v : Tests P p q} (hv : Supported v.val S)
    (hx : x ∉ S) : atFibre g h p q x v = 0 := by
  apply norm_eq_zero.mp
  have he := atFibre_norm_sq g h v x
  rw [point_off g h (.inl hv) hx,Complex.zero_re] at he
  exact sq_eq_zero_iff.mp he

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem tested_truncate {v : Tests P p q} (hv : Supported v.val S) :
    tested g h (truncate g h S f) v = tested g h f v := by
  funext x
  by_cases hx : x ∈ S
  · rw [tested,tested,truncate_mem g h hx]
  simp only [tested,atFibre_off g h hv hx,inner_zero_left]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem coeff_truncate_on {d : P.Inside ⊤} {L : Set (H d.val.dim)}
    (hs : d.val.e.symm '' L ⊆ S) (i : Slot d.val.dim 1 p q) :
    EqOn (fieldCoeff g h d (truncate g h S f) i) (fieldCoeff g h d f i) L := by
  intro z hz
  rw [coeff_truncate,Pi.mul_apply,Function.comp_apply,indicator_of_mem
    (hs (mem_image_of_mem _ hz)),one_mul]

variable (ha : IncreasesTo g a s) (hf : MeasurableCoefficients g h f)
    (hm : LocallyIntegrable (fieldMass g h s f) (dV g))

include ha hf hm

theorem regular_locally : RegularCoefficients g h f := by
  have hl (d : P.Inside ⊤) (i : Slot d.val.dim 1 p q) (L : Set (H d.val.dim))
      (hc : IsCompact L) (he : L ⊆ d.val.domain) :
      MemLp (fieldCoeff g h d f i) 2 (MeasureTheory.volume.restrict L) := by
    have hs := hc.image_of_continuousOn (d.val.e.continuousOn_symm.mono
      (show L ⊆ d.val.e.target from fun z hz => (he hz).1))
    apply ((truncate_regular g h ha hf hm hs).localL2 d i L hc he).ae_eq
    exact ae_restrict_of_forall_mem hc.measurableSet
      (fun _ hz => coeff_truncate_on g h (d := d) (L := L) Subset.rfl i hz)
  refine ⟨?_,hl,?_⟩
  · intro v
    obtain ⟨K,hK,hv⟩ := test_compact v
    rw [← tested_truncate g h hv]
    exact (truncate_regular g h ha hf hm hK).testable v
  · intro d i
    rw [locallyIntegrableOn_iff d.val.domain.isOpen.isLocallyClosed]
    intro L he hc
    have : IsFiniteMeasure (MeasureTheory.volume.restrict L) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hc.measure_lt_top⟩
    exact (hl d i L hc he).integrable (by norm_num)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
