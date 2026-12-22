module

public import ANNS.ChapterIII.KodairaDualJet

/-! # ANNS III.2.136. Tangent curves and realization of prescribed first directional derivatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open AnalyticGeometry.Modification
open QuotientCoherence (germAt)
open Atlas.DoublePoint
open scoped DualNumber

variable {L} (c : TestMap A x ℂ)

variable (A : Atlas X) (x : X)
def lineAt (v : H (A.chart x).dim) (t : ℂ) : H (A.chart x).dim :=
  (A.chart x).e x + t • v

theorem line_zero (v : H (A.chart x).dim) : lineAt A x v 0 = (A.chart x).e x := by
  simp [lineAt]

theorem line_analytic (v : H (A.chart x).dim) : AnalyticAt ℂ (lineAt A x v) 0 :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem line_deriv (v : H (A.chart x).dim) : HasDerivAt (lineAt A x v) v 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add ((A.chart x).e x)

def tangentCurve (v : H (A.chart x).dim) : TestMap A x ℂ where
  fn := (A.chart x).e.symm ∘ lineAt A x v
  zero := by rw [comp_apply,line_zero,(A.chart x).e.left_inv (A.mem x)]
  continuous := ((A.chart x).e.continuousAt_symm
    (by rw [line_zero]; exact (A.chart x).e.map_source (A.mem x))).comp
      (line_analytic A x v).continuousAt
  good f hf := (show AnalyticAt ℂ (f ∘ (A.chart x).e.symm) ((A.chart x).e x) from hf).comp_of_eq
    (line_analytic A x v) (line_zero A x v)

variable {A x} (v : H (A.chart x).dim)

theorem curve_coordinate (i : Fin (A.chart x).dim) :
    deriv ((fun z => (A.chart x).e z i - (A.chart x).e x i) ∘ (tangentCurve A x v).fn) 0 = v i := by
  have hh : ((fun z => (A.chart x).e z i - (A.chart x).e x i) ∘ (tangentCurve A x v).fn)
      =ᶠ[𝓝 (0:ℂ)] fun t => t * v i := by
    have h := (line_analytic A x v).continuousAt
    rw [ContinuousAt,line_zero] at h
    filter_upwards [h.eventually ((A.chart x).e.open_target.eventually_mem
      ((A.chart x).e.map_source (A.mem x)))] with t ht
    change (A.chart x).e ((A.chart x).e.symm (lineAt A x v t)) i - (A.chart x).e x i = _
    rw [(A.chart x).e.right_inv ht,lineAt,Pi.add_apply,Pi.smul_apply,add_sub_cancel_left]
    rfl
  rw [hh.deriv_eq]
  simp

theorem prescribe_direction {L : HolBundle.Object A 1} (h : Interpolates L) (e : L.data.Frame T) (hx : x ∈ T)
    (i : Fin (A.chart x).dim) :
    ∃ s : Global L, evalFrame L e x s = 0 ∧
      deriv ((fun z => evalFrame L e z s) ∘ (tangentCurve A x v).fn) 0 = v i := by
  let a := A.chart x
  let D : Opens X := ⟨a.e.source,a.e.open_source⟩
  let u := fun z => a.e z i - a.e x i
  have hd : x ∈ D := A.mem x
  have hu : ∀ z ∈ D, A.Good u z :=
    fun _ hz => (good_pi.mp (good_chart (A.admits_chart x) hz) i).sub (good_const _)
  let r := Atlas.ofGood A D u hu
  let p := tangentCurve A x v
  obtain ⟨t,ht⟩ := h.jet e hx (Ideal.Quotient.mk _ (germAt A.object hd r))
  have h₀ := RingHom.mem_ker.mp (first_square p (Ideal.Quotient.eq.mp ht))
  change tangentJet p (coefficient L e hx t 0 - germAt A.object hd r) = 0 at h₀
  rw [map_sub,sub_eq_zero,tangent_germ,tangent_section] at h₀
  refine ⟨L.data.fromSheaf ⊤ t,?_,?_⟩
  · exact (congrArg TrivSqZeroExt.fst h₀).trans (sub_self (a.e x i))
  have he : Atlas.extend r ∘ p.fn =ᶠ[𝓝 (0:ℂ)] u ∘ p.fn := by
    filter_upwards [p.near hd] with z hz
    exact Atlas.extend_eq r ⟨_,hz⟩
  exact (congrArg TrivSqZeroExt.snd h₀).trans (he.deriv_eq.trans (curve_coordinate v i))

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
