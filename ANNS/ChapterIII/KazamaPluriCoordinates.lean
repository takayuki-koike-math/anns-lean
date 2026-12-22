module

public import ANNS.ChapterIII.KazamaPuncturedChart
public import ANNS.ChapterIII.KazamaPuncturedCocycle
public import ANNS.ChapterIII.PluriharmonicAtlas

/-! # ANNS III.2.203. Pulling pluriharmonic functions into two product charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Punctured

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule
open OpenModel
set_option maxRecDepth 5700

variable (C : Cell a) (hC : region A hu C ≤ M A hu)

include hC in
theorem pluri_pull {g : M A hu → ℂ}
    (h : (model A hu).PluriharmonicOn g (inside (M A hu) (region A hu C))) :
    Pluriharmonic.On (coords ⁻¹' C.D) (g ∘ (chart A hu C).symm) := by
  intro t ht
  have b := in_target A hu C hC ht
  have y := (chart A hu C).map_target b
  have z := h _ (by rw [← chart_opens];exact y :
    (chart A hu C).symm t ∈ (inside (M A hu) (region A hu C) : Set (M A hu)))
  have k : Pluriharmonic.At (g ∘ (chart A hu C).symm)
      (chart A hu C ((chart A hu C).symm t)) :=
    (Atlas.pluri_iff (chart_admitted A hu C) y).mp z
  rwa [(chart A hu C).right_inv b] at k

include hC in
theorem at_project (hx : x ∈ C.D) (b : π A hu x ∈ M A hu) :
    (chart A hu C).symm (coords.symm x) = ⟨π A hu x,b⟩ := by
  apply Subtype.ext
  have t : coords (coords.symm x) ∈ C.D := by simpa
  exact (inverse_val A hu C hC t).trans (congrArg (π A hu) (coords.apply_symm_apply x))

theorem shifted (hx : x ∈ upstairs) : π A hu (twist a u x) = π A hu x := by
  simpa only [iter_one] using π_iter A hu 1 hx

def PluriDifference (s : (model A hu).Ring (PQ A hu)) : Prop :=
  ∃ l r : M A hu → ℂ, (model A hu).PluriharmonicOn l (P A hu) ∧
    (model A hu).PluriharmonicOn r (Q A hu) ∧ ∀ y : PQ A hu, r y - l y = s.val y

end ANNS.ChapterIII.Kazama.Suspension.Punctured
