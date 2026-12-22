module

public import ANNS.ChapterIII.AdjunctionMap

/-! # ANNS III.2.145 and Exercise III.3(i). Differentiating local defining functions and their unit multiples -/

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

open Atlas
variable {m n : ℕ} (a : A.Pure n) (b : B.Pure m) (F : Y → X)
    {p p' y : Y} {q q' x : X}

variable {g l u : X → ℂ}


def grad (q : X) (g : X → ℂ) (x : X) : H n →L[ℂ] ℂ :=
  fderiv ℂ (g ∘ (a.coord q).symm) (a.coord q x)

theorem grad_good (hg : A.Good g x) (hx : x ∈ (a.coord q).source) :
    A.Good (grad a q g) x :=
  (good_chart (a.admitted q) hx).postcomp ((good_iff (a.admitted q) hx).mp hg).fderiv

theorem composition (f : B.Regular A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) (hg : A.Good g (F y)) :
    grad b p (g ∘ F) y = (grad a q g (F y)).comp (mapD a b F p q y) := by
  let e := localChart b p
  let d := localChart a q
  have h := (coordinates (b.admitted p) (a.admitted q) hp hq).mp (f y)
  have he : (g ∘ F) ∘ e.e.symm =ᶠ[𝓝 (e.e y)] (g ∘ d.e.symm) ∘ e.coord d F := by
    filter_upwards [(e.e.tendsto_symm hp).eventually
      (h.1.eventually (d.e.eventually_left_inverse hq))] with z hz
    exact congrArg g hz.symm
  have hv : DifferentiableAt ℂ (g ∘ d.e.symm) (e.coord d F (e.e y)) := by
    rw [Chart.coord_at hp]
    exact ((good_iff (a.admitted q) hq).mp hg).differentiableAt
  change fderiv ℂ ((g ∘ F) ∘ e.e.symm) (e.e y) = _
  rw [he.fderiv_eq,fderiv_comp _ hv h.2.differentiableAt,Chart.coord_at hp]
  rfl

theorem grad_change (hg : A.Good g x) (hx : x ∈ (a.coord q).source)
    (hy : x ∈ (a.coord q').source) (v : H n) :
    grad a q g x v = grad a q' g x (a.velocity q q' x v) :=
  DFunLike.congr_fun (composition a a id A.identity hx hy hg) v

theorem grad_zero (he : g =ᶠ[𝓝 x] 0) (hx : x ∈ (a.coord q).source) :
    grad a q g x = 0 := by
  have e : g ∘ (a.coord q).symm =ᶠ[𝓝 (a.coord q x)] fun _ => (0:ℂ) :=
    he.comp_tendsto ((a.coord q).tendsto_symm hx)
  rw [grad,e.fderiv_eq,fderiv_const_apply]

theorem grad_product (hg : A.Good g x) (hu : A.Good u x) (hz : g x = 0)
    (he : l =ᶠ[𝓝 x] u * g) (hx : x ∈ (a.coord q).source) :
    grad a q l x = u x • grad a q g x := by
  have e : l ∘ (a.coord q).symm =ᶠ[𝓝 (a.coord q x)]
      (u ∘ (a.coord q).symm) * (g ∘ (a.coord q).symm) :=
    he.comp_tendsto ((a.coord q).tendsto_symm hx)
  rw [grad,grad,e.fderiv_eq,fderiv_mul ((good_iff (a.admitted q) hx).mp hu).differentiableAt
    ((good_iff (a.admitted q) hx).mp hg).differentiableAt]
  apply ContinuousLinearMap.ext
  intro v
  simp [(a.coord q).left_inv hx,hz]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction