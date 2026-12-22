module

public import ANNS.ChapterIII.KazamaPluriJump
public import ANNS.ChapterIII.KazamaPluriCoordinates

/-! # ANNS III.2.203. Obstruction to splitting by complex pluriharmonic functions on the manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1190000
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

theorem jump_formula {f : Space starPlane} {l r : M A hu → ℂ}
    (e : ∀ v : PQ A hu, r v - l v = (jump A hu f).val v)
    (hx : x ∈ (firstCell A starPlane).D) (hy : y ∈ (secondCell A starPlane).D)
    (j : π A hu y = π A hu x) :
    r ((chart A hu (secondCell A starPlane)).symm (coords.symm y)) -
      l ((chart A hu (firstCell A starPlane)).symm (coords.symm x)) =
      before A hu (seamOperator A hu f) x := by
  have i : π A hu x ∈ intersection A hu starPlane :=
    ⟨in_region A hu _ hx,⟨y,hy,j⟩⟩
  let v : PQ A hu := ⟨⟨π A hu x,in_domain A hu i⟩,i⟩
  have t : (chart A hu (secondCell A starPlane)).symm (coords.symm y) = v.val :=
    (at_project A hu _ le_sup_right hy (show π A hu y ∈ M A hu from
      Or.inr (in_region A hu _ hy))).trans (Subtype.ext j)
  have m : (chart A hu (firstCell A starPlane)).symm (coords.symm x) = v.val :=
    at_project A hu _ le_sup_left hx (in_domain A hu i)
  rw [m,t,e v,jump_at,before_eq A hu _ i]

theorem pluri_criterion (f : Space starPlane) (h : PluriDifference A hu (jump A hu f)) :
    Vertical.PluriSplit A (u:=u) f := by
  obtain ⟨l,r,hl,hr,e⟩ := h
  refine ⟨l ∘ (chart A hu (firstCell A starPlane)).symm,
    r ∘ (chart A hu (secondCell A starPlane)).symm,
    pluri_pull A hu (firstCell A starPlane) le_sup_left hl,
    pluri_pull A hu (secondCell A starPlane) le_sup_right hr,?_,?_⟩
  · intro x hx
    exact sub_eq_zero.mp ((jump_formula A hu e (x:=x) (y:=x)
      ⟨⟨A.lm.trans hx.1.1,hx.1.2⟩,hx.2⟩ ⟨⟨hx.1.1,hx.1.2.trans A.max_lt_top⟩,hx.2⟩
      rfl).trans (seam_mid A hu f hx))
  intro x hx
  exact (jump_formula A hu e (x:=x) (y:=twist a u x)
    ⟨⟨hx.1.1,hx.1.2.trans A.below⟩,hx.2⟩ ⟨A.shift_seam hx.1,circular_star hu _ hx.2⟩
    (shifted A hu (from_annulus A.pos hx.1))).trans (seam_val A hu f hx)

theorem bound_of_jump_pluri (k : Nonresonant u)
    (h : ∀ f : Space starPlane, PluriDifference A hu (jump A hu f)) : Bound u :=
  Vertical.bound_of_pluri A hu k fun f => pluri_criterion A hu f (h f)

theorem pluri_obstruction (k : Nonresonant u) (d : ¬ Bound u) :
    ∃ f : Space starPlane, ¬ PluriDifference A hu (jump A hu f) := by
  by_contra! t
  exact d (bound_of_jump_pluri A hu k t)

end ANNS.ChapterIII.Kazama.Suspension.Punctured
