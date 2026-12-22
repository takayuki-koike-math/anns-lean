module

public import ANNS.ChapterIII.KazamaProjectionDerived

/-! # ANNS III.2.198 (Kazama). The suspension, with the derived pullback and quotient topologies -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (S : Slice a) {g : ℂ → ℂ}
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
open ANNS.ChapterIII.Coherence
variable {P Q : Opens (Curve A)}
attribute [local instance] sheafModule
attribute [local instance] curveScalar
variable (hu : ‖u‖ = 1) {W L : Opens (Total A hu)}
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterIII.Kazama.InverseImage
set_option maxRecDepth 6500

def Statement (θ : ℝ) : Prop :=
  let _ := curveTopology A
  let _ := oneTopology A (phase_norm θ) circular_star
  let L := sheafH A (phase_norm θ) starPlane 1
  (∀ q : ℕ, 2 ≤ q → Subsingleton (sheafH A (phase_norm θ) starPlane q)) ∧
  (Bound (phase θ) →
    (∃ e : curveH A 1 ≃L[ℂ] L, ∀ x, e x = pullDerived A (phase_norm θ) starPlane 1 x) ∧
    Nonempty (L ≃L[ℂ] ℂ) ∧ Module.finrank ℂ L = 1) ∧
  (¬ Bound (phase θ) → ¬ T2Space L ∧ ¬ FiniteDimensional ℂ L)

theorem kazama {θ : ℝ} (h : Irrational θ) : Statement A θ := by
  let _ := curveTopology A
  let _ := oneTopology A (phase_norm θ) circular_star
  obtain ⟨i,j⟩ := sheaf_dichotomy A h
  exact ⟨higher A (phase_norm θ) circular_star,
    fun d => ⟨⟨classesEquiv A (phase_norm θ) d,pullDerived_iso A (phase_norm θ) d⟩,i d⟩,j⟩

def windows (ha : 1 < ‖a‖) : Windows a := (windows_exist ha).some

theorem kazama_of_norm (ha : 1 < ‖a‖) {θ : ℝ} (h : Irrational θ) :
    Statement (windows ha) θ := kazama (windows ha) h

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
