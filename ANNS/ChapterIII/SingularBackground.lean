module

public import ANNS.ChapterIII.SingularCurvature
public import ANNS.ChapterIII.SmoothLeviCurrent
public import ANNS.ChapterIII.WeightCurvature

/-! # ANNS III.2.112. Identification of the background term with the Chern curvature of the smooth line bundle -/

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

open Bidegree.WithFrame.Connection

open MeasureTheory Plurisubharmonic
open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} 
namespace SingularMetric

variable (h : L.SingularMetric) (a b : L.Display)


open Plurisubharmonic.PotentialCurrent Plurisubharmonic.Representation
open Atlas.Potential
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)
variable {U W : Opens X} {c : Chart X}
set_option backward.defeqAttrib.useBackward true

open OneOne Hypersurface Positivity MeasureCoefficients
open scoped TensorProduct

/-- In a frame, apply (149) to the positive smooth reference metric.
This matrix need not be positive. -/
def background (z : H a.dim) : Mat a.dim :=
  Levi.hessian (lift (h.reference.weight a ∘ a.e.symm)) z

theorem background_form {z : H a.dim} (hz : z ∈ a.domain) :
    evaluate a.domain z (Complex.I • h.reference.lineTheta a) =
      ppForm singleRow (h.background a z) :=
  h.reference.curvature_of_weight a hz (h.reference.weight a ∘ a.e.symm) EventuallyEq.rfl

theorem background_current :
    (ofSmooth h.reference).curvature a =
      matrixCurrent singleRow (regularMatrix MeasureTheory.volume a.domain (h.background a)) := by
  rw [curvature,smooth_weight,hessian_eq,smooth_entries (h.reference.smooth_weight a)]
  rfl

theorem curvature_formula :
    h.curvature a =
      matrixCurrent singleRow (regularMatrix MeasureTheory.volume a.domain (h.background a)) +
      hessianCurrent a.domain (h.correction ∘ a.e.symm) := by
  rw [h.curvature_decomposition a,h.background_current]

def Semipositive : Prop := ∀ a : L.Display, nonnegativeTrace a.domain (h.weight a ∘ a.e.symm)

theorem current_test (hn : 1 ≤ a.dim) :
    semipositiveHessian a.domain (h.weight a ∘ a.e.symm) hn ↔
      nonnegativeTrace a.domain (h.weight a ∘ a.e.symm) :=
  current_criterion (h.local_L1 a) hn

theorem rep_continuous {Ω : Opens (H n)} {f : H n → ℝ} {u : H n → WithBot ℝ}
    (hu : RepOn Ω f u) (hc : ContinuousOn f Ω) : EqOn u (Plane.ofReal f) Ω := by
  intro z hz
  have hl := hu.psh.le_of_ae Ω.isOpen (Plane.upper_iff.mpr hc.upperSemicontinuousOn) hu.ae.le hz
  apply le_antisymm hl
  by_contra! he
  obtain ⟨t,h₁,h₂⟩ := exists_between he
  obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h₁)
  have ha : ∀ᶠ y in 𝓝 z,u y < (b : WithBot ℝ) := by
    rw [← Ω.isOpen.nhdsWithin_eq hz]
    exact hu.psh.upper _ hz _ h₁
  have hb : ∀ᶠ y in 𝓝 z,b < f y :=
    (hc.continuousAt (Ω.isOpen.mem_nhds hz)).eventually (lt_mem_nhds (WithBot.coe_lt_coe.mp h₂))
  obtain ⟨W,hW,ho,hw⟩ := _root_.mem_nhds_iff.mp (ha.and hb)
  have hd := Measure.dense_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hu.ae)
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := _root_.mem_closure_iff.mp (hd z) _ (ho.inter Ω.isOpen) ⟨hw,hz⟩
  exact ((hW hy).1.trans (WithBot.coe_lt_coe.mpr (hW hy).2)).ne (he hy')

theorem smooth_semipositive_iff (g : L.Metric) :
    (ofSmooth g).Semipositive ↔ ∀ a : L.Display,g.SemipositiveCurvature a := by
  unfold Semipositive
  refine forall_congr' fun a ↦ ?_
  rw [weak_iff ((ofSmooth g).local_L1 a),smooth_weight,← g.psh_iff_curvature a,g.psh_coordinates a]
  refine ⟨?_,fun hp ↦ ⟨_,hp,EventuallyEq.rfl⟩⟩
  rintro ⟨u,hu⟩
  exact hu.psh.congr a.domain.isOpen (rep_continuous hu (g.smooth_weight a).continuousOn)

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
