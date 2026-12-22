module

public import ANNS.ChapterIII.NadelFramed

/-! # ANNS III.2.135. Reconstructing a locally weighted field using tests supported in a display -/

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
theorem scalar_cut (hS : IsClosed S) (hC : ∀ x ∈ S,IntegrableAtFilter
    (ScalarMass h s C) (𝓝 x) (dV g)) :
    LocallyIntegrable (S.indicator (ScalarMass h s C)) (dV g) := by
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨K,hk,hi⟩ := hC x hx
    exact ⟨K,hk,hi.indicator hS.measurableSet⟩
  exact ⟨Sᶜ,hS.isOpen_compl.mem_nhds hx,integrableOn_zero.congr_fun
    (fun _ hy => (indicator_of_notMem hy _).symm) hS.measurableSet.compl⟩

theorem scalar_times_test {v : Tests P p q} (hS : IsClosed S) (hv : Supported v.val S)
    (hm : AEMeasurable C (dV g))
    (hC : ∀ x ∈ S,IntegrableAtFilter (ScalarMass h s C) (𝓝 x) (dV g)) :
    FiniteFieldMass g h s (fun y => C y • atFibre g h p q y v) := by
  constructor
  · intro a i
    have he : fieldCoeff g h a (fun y => C y • atFibre g h p q y v) i =
        (C ∘ a.val.e.symm) * fieldCoeff g h a (fun y => atFibre g h p q y v) i := by
      funext z
      by_cases hz : z ∈ a.val.domain <;> simp [fieldCoeff,hz]
    rw [he]
    have hc := hm.measurable_mk
    have ht := ((hc.comp_aemeasurable ((a.val.e.continuousOn_symm.mono
      (show (a.val.domain : Set _) ⊆ a.val.e.target from inter_subset_left)).aemeasurable
        (μ := MeasureTheory.volume) a.val.domain.isOpen.measurableSet))).congr
        (ae_in_display g a.val hm.ae_eq_mk.symm)
    exact ht.mul ((represents_test g h v).coefficients g h a i)
  · let := A.locallyCompact
    have he : fieldMass g h s (fun y => C y • atFibre g h p q y v) =
        fun y => (point g h v.val v.val y).re * S.indicator (ScalarMass h s C) y := by
      funext y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy,fieldMass,ScalarMass,norm_smul,mul_pow,atFibre_norm_sq]
        ring
      rw [indicator_of_notMem hy,fieldMass,atFibre_off g h hv hy]
      simp
    rw [he]
    exact (scalar_cut g h hS hC).continuous_mul (Complex.continuous_re.comp (point_continuous g h v.val v.val))


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
