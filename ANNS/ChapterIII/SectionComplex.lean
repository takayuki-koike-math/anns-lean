module

public import ANNS.ChapterIII.SectionCompact

/-! # III.2.166. Complex Fréchet structure with the given scalar morphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1170000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]

/-- Complex multiplication is induced by a morphism of the whole sheaf. -/
def scalarEnd (M : SheafOfModules.{0} X.R) (z : ℂ) : M ⟶ M where
  val := {
    app U := ModuleCat.ofHom (X := Sec M U.unop) (Y := Sec M U.unop) {
      toFun := fun s ↦ constant X U.unop z • s
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun a s ↦ by
        change constant X U.unop z • (a • s) = a • (constant X U.unop z • s)
        rw [← mul_smul, ← mul_smul, X.T.comm] }
    naturality := by
      intro U V i
      ext s
      exact (map_smul (res M i.unop.le) z (show Sec M U.unop from s)).symm }

namespace Cover

variable (D : Cover M U)

theorem coeff_continuous (z : ℂ) :
    let _ := D.H.t
    Continuous (fun s : Sec M U ↦ z • s) :=
  by
    let _ := D.H.t
    exact D.continuous_action D (scalarEnd M z)

theorem complex_continuous :
    let _ := D.H.t
    ContinuousSMul ℂ (Sec M U) := by
  let _ := D.H.t
  let _ := D.H.smul
  let _ := D.H.add
  constructor
  have h : Continuous (fun p : ℂ × Sec M U ↦ p.1.re • p.2 + p.1.im • (Complex.I • p.2)) :=
    ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
      ((Complex.continuous_im.comp continuous_fst).smul
        ((D.coeff_continuous Complex.I).comp continuous_snd))
  apply h.congr
  intro p
  rw [real_apply,real_apply,← mul_smul,← add_smul,Complex.re_add_im]

open scoped ComplexOrder in
theorem complex_convex :
    let _ := D.H.t
    LocallyConvexSpace ℂ (Sec M U) := by
  let _ := D.H.t
  let _ := D.H.convex
  constructor
  intro s
  apply hasBasis_self.mpr
  intro U h
  obtain ⟨V,⟨m,c⟩,i⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) s).mem_iff.mp h
  refine ⟨V,m,?_,i⟩
  intro x hx y hy a b ha hb e
  obtain ⟨pa,qa⟩ := Complex.nonneg_iff.mp ha
  obtain ⟨pb,qb⟩ := Complex.nonneg_iff.mp hb
  have ea : (a.re : ℂ) = a := Complex.ext rfl qa
  have eb : (b.re : ℂ) = b := Complex.ext rfl qb
  have g := c hx hy pa pb (congrArg Complex.re e)
  rw [real_apply,real_apply,ea,eb] at g
  exact g

open scoped ComplexOrder in
theorem polynormable :
    let _ := D.H.t
    PolynormableSpace ℂ (Sec M U) := by
  let _ := D.H.t
  let _ := D.H.add
  let _ := D.H.smul
  let _ := D.complex_continuous
  let _ := D.complex_convex
  exact LocallyConvexSpace.toPolynormableSpace

end Cover

end ANNS.ChapterIII.SectionTopology


