module

public import ANNS.ChapterIII.KazamaLogSplitting

/-! # ANNS III.2.203. Exponential separation is equivalent to pluriharmonic splitting on the two-set cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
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

theorem split_constant (b : ℂ) : PluriDifference A hu (jump A hu (constants b)) := by
  let C := firstCell A starPlane
  let D := secondCell A starPlane
  refine ⟨radiusLog A hu C b,radiusLog A hu D b,
    radiusLog_pluri A hu C b,radiusLog_pluri A hu D b,?_⟩
  rintro ⟨⟨v,hv⟩,h⟩
  have i : v ∈ intersection A hu starPlane := h
  rw [intersection_eq A hu circular_star] at i
  obtain ⟨x,(hx|hx),rfl⟩ := i
  · have k : x ∈ C.D := ⟨⟨A.lm.trans hx.1.1,hx.1.2⟩,hx.2⟩
    have j : x ∈ D.D := ⟨⟨hx.1.1,hx.1.2.trans A.max_lt_top⟩,hx.2⟩
    let y : PQ A hu := ⟨⟨π A hu x,hv⟩,h⟩
    have e : (jump A hu (constants b)).val y = 0 :=
      (jump_at A hu _ y).trans ((before_eq A hu _ (show π A hu x ∈ intersection A hu starPlane
        from h)).symm.trans (seam_mid A hu (constants b) hx))
    change radiusLog A hu D b y.val - radiusLog A hu C b y.val = (jump A hu (constants b)).val y
    rw [radiusLog_at A hu D b j y.val rfl,radiusLog_at A hu C b k y.val rfl,sub_self,e]
  have k : x ∈ C.D := ⟨⟨hx.1.1,hx.1.2.trans A.below⟩,hx.2⟩
  have j : twist a u x ∈ D.D := ⟨A.shift_seam hx.1,circular_star hu _ hx.2⟩
  let y : PQ A hu := ⟨⟨π A hu x,hv⟩,h⟩
  have e : (jump A hu (constants b)).val y = b :=
    (jump_at A hu _ y).trans ((before_eq A hu _ (show π A hu x ∈ intersection A hu starPlane
      from h)).symm.trans ((seam_val A hu (constants b) hx).trans
        ((extend_eq _ hx.2).trans (constant_value b _))))
  change radiusLog A hu D b y.val - radiusLog A hu C b y.val = (jump A hu (constants b)).val y
  rw [radiusLog_at A hu D b j y.val (shifted A hu (C.sub k)),radiusLog_at A hu C b k y.val rfl,e]
  exact logNorm_diff A b (C.sub k)

theorem pluri_of_bound (d : Bound u) (s : (model A hu).Ring (PQ A hu)) :
    PluriDifference A hu s := by
  obtain ⟨l,r,b,e⟩ := split_inside A hu d s
  obtain ⟨L,R,hL,hR,j⟩ := split_constant A hu b
  refine ⟨Atlas.extend l + L,Atlas.extend r + R,
    fun v hv => (Atlas.extend_good l hv).pluri.add (hL v hv),
    fun v hv => (Atlas.extend_good r hv).pluri.add (hR v hv),fun x => ?_⟩
  have a : Atlas.extend l x.val = l.val ⟨x.val,x.property.1⟩ :=
    Atlas.extend_eq l ⟨x.val,x.property.1⟩
  have m : Atlas.extend r x.val = r.val ⟨x.val,x.property.2⟩ :=
    Atlas.extend_eq r ⟨x.val,x.property.2⟩
  rw [e,← j,Pi.add_apply,Pi.add_apply,a,m]
  ring

theorem pluri_iff_bound (k : Nonresonant u) :
    (∀ s : (model A hu).Ring (PQ A hu), PluriDifference A hu s) ↔ Bound u :=
  ⟨fun h => bound_of_jump_pluri A hu k fun f => h (jump A hu f),pluri_of_bound A hu⟩

end ANNS.ChapterIII.Kazama.Suspension.Punctured

