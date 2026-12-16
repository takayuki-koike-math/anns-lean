module

public import ANNS.ChapterII.PlaneSmoothSections

/-! # ANNS Exercise II.1. The sheaf map in the frame d conjugate z -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Metric

namespace ANNS.ChapterII

open scoped ContDiff Manifold
open FunctionRegularity SheafModules CauchyOperator ANNS.OneVariable.Radial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace PlaneDolbeault

variable {Ω : Opens ℂ} {U V : Opens (TopCat.of Ω)}

abbrev A (Ω : Opens ℂ) : SheafOfModules.{0} (scalars Ω).sheaf :=
  (SheafOfModules.restrictScalars (localToSmooth 𝓘(ℝ,ℂ) (TopCat.of Ω)
    (Int.castRingHom ℂ).range)).obj (Regular (smooth Ω).sheaf)

/-- A smooth (0,1)-form is represented by its coefficient in the global frame d conjugate z. -/
def coeff (f : (smooth Ω).ring U) : (smooth Ω).ring U :=
  ⟨fun x ↦ barred (extFun f.val) (coord x),
    of_plane (barred_smooth (coord_range U) ((smooth_iff f.val).mp f.property))⟩

theorem barred_congr {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝 x] g) : barred f x = barred g x := by
  simp only [barred,D,h.fderiv_eq (𝕜 := ℝ)]

theorem coeff_add (f g : (smooth Ω).ring U) : coeff (f+g) = coeff f + coeff g := by
  apply Subtype.ext
  funext x
  have h := pull_eq (f+g).val (fun z ↦ extFun f.val z + extFun g.val z) x
    (fun y ↦ by rw [ext_coord,ext_coord];rfl)
  change barred (extFun (f+g).val) (coord x) = barred (extFun f.val) (coord x) +
    barred (extFun g.val) (coord x)
  rw [barred_congr h]
  simp only [barred,D,fderiv_fun_add ((at_point f x).differentiableAt (by simp))
    ((at_point g x).differentiableAt (by simp)),add_apply]
  ring

def scalarIn (a : (scalars Ω).ring U) : (smooth Ω).ring U :=
  (localToSmooth 𝓘(ℝ,ℂ) (TopCat.of Ω) (Int.castRingHom ℂ).range).hom.app (op U) a

theorem coeff_mul (a : (scalars Ω).ring U) (f : (smooth Ω).ring U) :
    coeff (scalarIn a * f) = scalarIn a * coeff f := by
  apply Subtype.ext
  funext x
  have h := pull_eq (scalarIn a * f).val (fun z ↦ extFun a.val z * extFun f.val z) x
    (fun y ↦ by rw [ext_coord,ext_coord];rfl)
  have ht : extFun (scalarIn a * f).val =ᶠ[𝓝 (coord x)] fun z ↦ a.val x * extFun f.val z :=
    h.trans ((scalar_const a x).mul (EventuallyEq.refl _ _))
  change barred (extFun (scalarIn a * f).val) (coord x) = a.val x * barred (extFun f.val) (coord x)
  rw [barred_congr ht]
  simp only [barred,D,fderiv_const_mul ((at_point f x).differentiableAt (by simp)),
    smul_apply,smul_eq_mul]
  ring

def dApp (U : Opens (TopCat.of Ω)) : (A Ω).val.obj (op U) ⟶ (A Ω).val.obj (op U) where
  hom'.toFun := fun f ↦ coeff (U := U) f
  hom'.map_add' := coeff_add
  hom'.map_smul' a f := coeff_mul a f

def d (Ω : Opens ℂ) : A Ω ⟶ A Ω where
  val := {
    app := fun U ↦ dApp U.unop
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      ext f
      let g : (smooth Ω).ring U.unop := f
      let v := (smooth Ω).restrict i.unop g
      apply Subtype.ext
      funext x
      exact barred_congr (pull_eq v.val (extFun g.val) x
        (fun y ↦ (ext_coord g.val ⟨y.val,i.unop.le y.property⟩).symm)) }

end PlaneDolbeault

end ANNS.ChapterII
