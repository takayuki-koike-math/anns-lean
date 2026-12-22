module

public import ANNS.ChapterIII.KazamaVertical
public import ANNS.ChapterIII.KazamaEulerSeam

/-! # ANNS III.2.203. Pluriharmonic lifts of the seam force solvability of the differentiated jump -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Vertical

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology ANNS.ChapterIII
open scoped Topology ContDiff
open ComplexTangent
variable {u z w a : ℂ} {x : ℂ × ℂ} {F G : H 2 → ℂ}
variable {B : Set (ℂ × ℂ)} {r R : ℝ}

theorem sub_deriv {f g : ℂ × ℂ → ℂ} (h : DifferentiableAt ℝ f x)
    (k : DifferentiableAt ℝ g x) (v : ℂ × ℂ) :
    Wirtinger.D (f-g) x v = Wirtinger.D f x v - Wirtinger.D g x v := by
  simp only [Wirtinger.D,fderiv_sub h k,sub_apply]
  ring

theorem rep_vert (h : Pluri (patch starPlane r R) F) (hx : x ∈ patch starPlane r R) :
    rep (put (vertical_hol (patch_open _ _ _) h)) x = vertical F x :=
  (read_eq _ ⟨x,hx⟩).symm.trans (read_put _ _)

variable (A : Windows a) (hu : ‖u‖ = 1)

def PluriSplit (f : Space starPlane) : Prop :=
  ∃ F G : H 2 → ℂ, Pluri (patch starPlane A.l A.M) F ∧ Pluri (patch starPlane A.m A.top) G ∧
    (∀ x ∈ patch starPlane A.m A.M, lift G x = lift F x) ∧
    (∀ x ∈ patch starPlane A.l A.h, lift G (twist a u x) - lift F x = Euler.writeFn f x.2)

theorem pluri_boundary (f : Space starPlane) (h : PluriSplit A (u:=u) f) :
    seamOnly A (Euler.weighted f) ∈ (differential A (circular_star hu)).range := by
  obtain ⟨F,G,hF,hG,mid,seam⟩ := h
  let l := put (vertical_hol (patch_open _ _ _) hF)
  let t := put (vertical_hol (patch_open _ _ _) hG)
  refine ⟨(l,t),Prod.ext ?_ ?_⟩
  · apply band_ext
    intro v
    let i : v.val ∈ patch starPlane A.l A.M :=
      ⟨⟨A.lm.trans v.property.1.1,v.property.1.2⟩,v.property.2⟩
    let j : v.val ∈ patch starPlane A.m A.top :=
      ⟨⟨v.property.1.1,v.property.1.2.trans A.max_lt_top⟩,v.property.2⟩
    have e : lift G =ᶠ[𝓝 v.val] lift F :=
      ((patch_open starPlane A.m A.M).eventually_mem v.property).mono mid
    change readBand (differential A (circular_star hu) (l,t)).1 v = 0
    rw [middle_apply]
    change rep t v.val - rep l v.val = _
    exact sub_eq_zero.mpr ((rep_vert hG j).trans
      ((Wirtinger.D_congr e (0,v.val.2)).trans (rep_vert hF i).symm))
  apply band_ext
  intro v
  let i : v.val ∈ patch starPlane A.l A.M :=
    ⟨⟨v.property.1.1,v.property.1.2.trans A.below⟩,v.property.2⟩
  let j : twist a u v.val ∈ patch starPlane A.m A.top :=
    ⟨A.shift_seam v.property.1,circular_star hu _ v.property.2⟩
  have e : (lift G ∘ twist a u - lift F) =ᶠ[𝓝 v.val] Euler.writeFn f ∘ Prod.snd :=
    ((patch_open starPlane A.l A.h).eventually_mem v.property).mono seam
  have b : DifferentiableAt ℝ (lift G ∘ twist a u) v.val :=
    (lift_diff hG j).comp v.val ((diagonal a u).differentiableAt.restrictScalars ℝ)
  change readBand (differential A (circular_star hu) (l,t)).2 v =
    readBand (embed A.l A.h (Euler.weighted f)) v
  rw [seam_apply,read_embed]
  change rep t (twist a u v.val) - rep l v.val = _
  have k := Wirtinger.D_congr e (0,v.val.2)
  rw [sub_deriv b (lift_diff hF i),diagonal_vertical hG j,weight_deriv f v.property.2] at k
  exact (congrArg₂ (·-·) (rep_vert hG j) (rep_vert hF i)).trans k

attribute [local instance] sheafModule

include hu in
theorem bound_of_pluri (k : Nonresonant u) (h : ∀ f : Space starPlane, PluriSplit A (u:=u) f) :
    Bound u := by
  by_contra d
  obtain ⟨f,e⟩ := seam_outside A hu k d
  have t := pluri_boundary A hu f (h f)
  rw [exactOne A hu circular_star,LinearMap.mem_ker] at t
  exact e ((seam_connect A hu _).trans t)

end ANNS.ChapterIII.Kazama.Suspension.Vertical
