module

public import ANNS.ChapterIII.AdjunctionNormal
public import ANNS.ChapterIII.KodairaDirections

/-! # ANNS III.2.145 and Exercise III.3(i). Testing defining equations on dual numbers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas KodairaEmbedding
open QuotientCoherence (germAt)
open IsLocalRing
variable {x : X} {U : Opens X}

def nativeGrad (A : ComplexGeometry.Atlas X) (x : X) (g : X → ℂ) : H (A.chart x).dim →L[ℂ] ℂ :=
  fderiv ℂ (g ∘ (A.chart x).e.symm) ((A.chart x).e x)

theorem jet_value {g : X → ℂ} (v : H (A.chart x).dim) (hx : x ∈ U) (r : A.Ring U)
    (hg : A.Good g x) (h : ∀ z : U, r.val z = g z) :
    (tangentJet (tangentCurve A x v) (germAt A.object hx r)).snd = nativeGrad A x g v := by
  let c := tangentCurve A x v
  have he : Atlas.extend r ∘ c.fn =ᶠ[𝓝 (0:ℂ)] g ∘ c.fn := by
    filter_upwards [c.near hx] with z hz
    exact (Atlas.extend_eq r ⟨_,hz⟩).trans (h _)
  have ha : AnalyticAt ℂ (g ∘ (A.chart x).e.symm) ((A.chart x).e x) := hg
  rw [tangent_germ _ hx r]
  exact he.deriv_eq.trans (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_deriv A x v) (line_zero A x v).symm).deriv

theorem tangent_zero (v : H (A.chart x).dim)
    (h : maximalIdeal (LocalRing A.object x) ≤ RingHom.ker (tangentJet (tangentCurve A x v))) :
    v = 0 := by
  ext i
  let a := A.chart x
  let D : Opens X := ⟨a.e.source,a.e.open_source⟩
  let u := fun z => a.e z i - a.e x i
  have hd : x ∈ D := A.mem x
  have hu : ∀ z ∈ D, A.Good u z :=
    fun _ hz => (good_pi.mp (good_chart (A.admits_chart x) hz) i).sub (good_const _)
  let r := Atlas.ofGood A D u hu
  let p := tangentCurve A x v
  have hm : germAt A.object hd r ∈ maximalIdeal (LocalRing A.object x) := by
    rw [← A.object.germValue_eq_zero,← tangent_first p,tangent_germ p hd r]
    exact sub_self (a.e x i)
  have hz := RingHom.mem_ker.mp (h hm)
  rw [tangent_germ _ hd r] at hz
  have he : Atlas.extend r ∘ p.fn =ᶠ[𝓝 (0:ℂ)] u ∘ p.fn := by
    filter_upwards [p.near hd] with z hz
    exact Atlas.extend_eq r ⟨_,hz⟩
  exact (he.deriv_eq.trans (curve_coordinate v i)).symm.trans (congrArg TrivSqZeroExt.snd hz)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction