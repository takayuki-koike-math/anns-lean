module

public import ANNS.ChapterIII.IntrinsicFormDensity
public import ANNS.ChapterIII.HermitianVolumeIntegral

/-! # ANNS III.2.105. Local expression of the integral of a top component with the exact normalization -/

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

theorem value_continuousOn (α : P.BaseForm U) : ContinuousOn (value g α) U := by
  intro y hy
  obtain ⟨a,ha⟩ := inside P hy
  have hs := (value_smooth g α a).continuousOn.continuousAt
    (a.val.domain.isOpen.mem_nhds (a.val.to_domain ha))
  have hc := hs.comp (a.val.e.continuousAt (a.val.source ha))
  have he : value g α =ᶠ[𝓝 y] value g α ∘ a.val.e.symm ∘ a.val.e := by
    filter_upwards [a.val.e.open_source.mem_nhds (a.val.source ha)] with t ht
    simp only [Function.comp_apply,a.val.e.left_inv ht]
  exact (hc.congr_of_eventuallyEq he).continuousWithinAt

theorem value_continuous (α : P.BaseForm ⊤) : Continuous (value g α) :=
  continuousOn_univ.mp (value_continuousOn g α)

theorem cancel_volume (α : P.BaseForm U) (a : P.Inside U) {z : H a.val.dim}
    (hz : z ∈ a.val.domain) :
    (factor g a.val.e z : ℂ) * value g α (a.val.e.symm z) =
      2 ^ a.val.dim * density _ (Bidegree.evaluate a.val.domain z (α.val a)) := by
  have hp := (baseEntries_valid g a.val.admitted hz.1).1.det_pos
  have hd : (((baseEntries g a.val.e z).det.re : ℂ)) = (baseEntries g a.val.e z).det := by
    apply Complex.ext
    · rfl
    · exact (Complex.pos_iff.mp hp).2
  rw [value_chart g α a hz,localDensity,quotient,factor,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat,hd,
    mul_assoc]
  exact congrArg _ (mul_div_cancel₀ _ hp.ne')

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

def integral (α : P.BaseForm ⊤) : ℂ := ∫ y, value g α y ∂dV g

theorem integral_chart (α : P.BaseForm ⊤) (a : P.Inside ⊤)
    (hs : ∀ y ∉ a.val.base, value g α y = 0) :
    integral g α = 2 ^ a.val.dim *
      ∫ z in (a.val.domain : Set (H a.val.dim)),
        density _ (Bidegree.evaluate a.val.domain z (α.val a)) ∂MeasureTheory.volume := by
  rw [integral,← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    integral_subset g a.val.admitted a.val.base.isOpen.measurableSet a.val.source
      (value_continuous g α).stronglyMeasurable,← integral_const_mul]
  exact setIntegral_congr_fun a.val.domain.isOpen.measurableSet fun _ hz ↦ cancel_volume g α a hz

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
