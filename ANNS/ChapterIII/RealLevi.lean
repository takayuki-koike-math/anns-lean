module

public import ANNS.ChapterIII.RealAtlas
public import ANNS.ChapterIII.LeviConvexification

/-! # ANNS III.2.154. Real Hesse forms and positive Levi directions at critical points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ComplexTangent ComplexGeometry Filter Set
open scoped ContDiff Manifold Topology
open Jet Plurisubharmonic.Chain
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)

theorem coe_chart (f : X → ℝ) (x : X) :
    (f ∘ (coord d x).symm) ∘ (E n) = f ∘ (d.coord x).symm := by
  ext z
  change f ((d.coord x).symm ((E n).symm (E n z))) = _
  rw [(E n).symm_apply_apply]
  rfl

theorem chart_smooth (f : X → ℝ) (x : X) :
    letI := charted d
    ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ f →
      ContDiffAt ℝ ∞ (f ∘ (coord d x).symm) (coord d x x) := by
  let := charted d
  intro h
  have k := h x
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at k
  exact k.2

theorem smooth (f : X → ℝ) :
    letI := charted d
    ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ f → A.RealCOn ∞ f univ := by
  let := charted d
  intro h x _
  apply (Atlas.realC_iff (d.admitted x) (d.mem x)).mpr
  change ContDiffAt ℝ ∞ (f ∘ (d.coord x).symm) (d.coord x x)
  rw [← coe_chart d]
  exact (chart_smooth d f x h).comp (f:= ⇑(E n)) (d.coord x x) (E n).contDiff.contDiffAt

theorem first_zero {f : R n → ℝ} {x : H n} (h : ContDiffAt ℝ 2 f (E n x))
    (e : fderiv ℝ (f ∘ E n) x = 0) : fderiv ℝ f (E n x) = 0 := by
  rw [fderiv_comp x (h.differentiableAt (by norm_num)) (E n).differentiableAt] at e
  ext v
  obtain ⟨w,rfl⟩ := (E n).surjective v
  rw [(E n).hasFDerivAt.fderiv] at e
  exact DFunLike.congr_fun e w

theorem rotate_second {f : R n → ℝ} {x : H n} (h : ContDiffAt ℝ 2 f (E n x))
    (v : H n) :
    sndD (f ∘ E n) x v v = sndD f (E n x) (E n v) (E n v) := by
  let L := (E n).toContinuousLinearMap
  change sndD (f ∘ L) x v v = _
  rw [sndD_comp (f:= ⇑L) h L.contDiff.contDiffAt,sndD_linear,map_zero,zero_add,L.fderiv]
  rfl

def PositivePair (f : R n → ℝ) (x : R n) : Prop :=
  ∃ v, 0 < sndD f x v v + sndD f x (J n v) (J n v)

theorem toLevi {f : R n → ℝ} {x : H n} (h : ContDiffAt ℝ 2 f (E n x))
    (p : PositivePair f (E n x)) : ∃ v, 0 < quad (f ∘ E n) x v := by
  obtain ⟨w,i⟩ := p
  obtain ⟨v,rfl⟩ := (E n).surjective w
  rw [rotate] at i
  refine ⟨v,?_⟩
  rw [quad_real,rotate_second h,rotate_second h]
  exact div_pos i (by norm_num)

theorem critical (f : X → ℝ) :
    letI := charted d
    ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ) ∞ f →
      (∀ x, fderiv ℝ (f ∘ (coord d x).symm) (coord d x x) = 0 →
        PositivePair (f ∘ (coord d x).symm) (coord d x x)) → Direction.Critical d f := by
  let := charted d
  intro h k x e
  rw [← coe_chart d] at e ⊢
  have j : ContDiffAt ℝ 2 (f ∘ (coord d x).symm) (E n (d.coord x x)) :=
    (chart_smooth d f x h).of_le (by simp)
  exact toLevi j (k x (first_zero j e))

end ANNS.ChapterIII.QConvexity.RealModel

