module

public import ANNS.ChapterIII.SectionOverlap

/-! # III.2.166. Constants and real linearity of local presentations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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
open scoped Oka.Grauert.Cut.Charts

abbrev constant (X : AnalyticSpace) (U : Opens X) : ℂ →+* Coeff X.R U :=
  (ρ X.R le_top).comp X.scalars

scoped instance complex (M : SheafOfModules.{0} X.R) (U : Opens X) :
    Module ℂ (Sec M U) := Module.compHom _ (constant X U)

scoped instance real (M : SheafOfModules.{0} X.R) (U : Opens X) :
    Module ℝ (Sec M U) := Module.compHom _ ((constant X U).comp Complex.ofRealHom)

theorem complex_apply (z : ℂ) (s : Sec M U) : z • s = constant X U z • s := rfl

theorem real_apply (r : ℝ) (s : Sec M U) : r • s = (r : ℂ) • s := rfl

scoped instance tower (M : SheafOfModules.{0} X.R) (U : Opens X) :
    IsScalarTower ℝ ℂ (Sec M U) :=
  ⟨fun r z s ↦ by rw [real_apply, ← mul_smul]; rfl⟩

def res (M : SheafOfModules.{0} X.R) (j : V ≤ U) : Sec M U →ₗ[ℂ] Sec M V where
  toFun := rst M j
  map_add' _ _ := map_add _ _ _
  map_smul' z s := by
    rw [complex_apply, rst_smul]
    exact congrArg (· • rst M j s) (Transfer.rr j le_top (X.scalars z))

def transform (v : M ⟶ N) (U : Opens X) : Sec M U →ₗ[ℂ] Sec N U where
  toFun := action v U
  map_add' := map_add _
  map_smul' z s := map_smul (action v U) (constant X U z) s

namespace Source

variable (C : Source X U)

theorem real_coeff (r : ℝ) (a : C.E) :
    C.coeff (r • a) = constant X U (r : ℂ) * C.coeff a := by
  have hg : Charts.ground C.P.A C.D r =
      ρ C.P.A.R le_top (C.P.atlas.scalars (r : ℂ)) := by
    apply C.P.A.ext
    intro p
    exact (Charts.Context.value p r).trans
      ((C.P.A.res le_top p _).trans (C.P.atlas.ev_scalars _ _)).symm
  rw [Charts.Context.real C.D r a,hg,map_mul]
  exact congrArg (· * C.coeff a) (read_const C.f C.D C.inside r)

def linear (s : I → Sec M U) : (I → C.E) →ₗ[ℝ] Sec M U where
  toFun := C.combine s
  map_add' a b := by simp only [combine,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' r a := by
    change C.combine s (r • a) = constant X U (r : ℂ) • C.combine s a
    simp only [combine,Pi.smul_apply,real_coeff,mul_smul,Finset.smul_sum]

end Source

end ANNS.ChapterIII.SectionTopology

