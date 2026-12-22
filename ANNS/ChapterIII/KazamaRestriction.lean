module

public import ANNS.ChapterIII.KazamaPuncture
public import Mathlib.Algebra.Colimit.Module

/-! # ANNS III.2.199–200. Restriction on the actual compact-open spaces and on the possibly non-Hausdorff quotients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
variable {W : Opens ℂ} {r s : ℝ}

def element {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f U) : Space U := make h

theorem element_eval {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f U) (z : U) :
    values U (element h) z = f z.val := rfl

def cut (h : V ≤ U) (f : Space U) : Space V :=
  element ((analytic f).mono h)

theorem cut_eval (h : V ≤ U) (f : Space U) (z : V) :
    values V (cut h f) z = values U f ⟨z.val,h z.property⟩ :=
  extend_eq _ (h z.property)

def inclusionOf (h : V ≤ U) : C(↥V,↥U) :=
  ⟨fun z => ⟨z.val,h z.property⟩,continuous_subtypeVal.subtype_mk _⟩

theorem cut_cont (h : V ≤ U) : Continuous (cut h) := by
  change Continuous (fun f : Space U => (show Hol V from cut h f))
  apply continuous_induced_rng.mpr
  exact ((ContinuousMap.compCLM ℂ ℂ (inclusionOf h)).comp (values U)).continuous.congr
    fun f => ContinuousMap.ext (fun z => (cut_eval h f z).symm)

def restrict (h : V ≤ U) : Space U →L[ℂ] Space V where
  toFun := cut h
  map_add' f g := by
    apply values_ext
    intro z
    simp only [cut_eval,map_add,ContinuousMap.add_apply]
  map_smul' c f := by
    apply values_ext
    intro z
    simp only [cut_eval,map_smul,ContinuousMap.smul_apply,RingHom.id_apply]
  cont := cut_cont h

theorem restrict_op (p : stable u U) (q : stable u V) (h : V ≤ U) (f : Space U) :
    restrict h (operator p f) = operator q (restrict h f) := by
  apply values_ext
  intro z
  change values V (cut h _) z = values V (operator q (cut h _)) z
  rw [cut_eval,values_formula,values_formula,cut_eval,cut_eval]
  rfl

def res (p : stable u U) (q : stable u V) (h : V ≤ U) : Coker p →L[ℂ] Coker q where
  toLinearMap := (operator p).range.mapQ (operator q).range (restrict h).toLinearMap (by
    rintro _ ⟨f,rfl⟩
    exact ⟨restrict h f,(restrict_op p q h f).symm⟩)
  cont := (operator p).range.isQuotientMap_mkQ.continuous_iff.mpr
    ((operator q).range.continuous_mkQ.comp (restrict h).continuous)

def proj (p : stable u U) : Space U →L[ℂ] Coker p :=
  ⟨(operator p).range.mkQ,(operator p).range.continuous_mkQ⟩

theorem res_proj (p : stable u U) (q : stable u V) (h : V ≤ U) (f : Space U) :
    res p q h (proj p f) = proj q (cut h f) := rfl

theorem res_self (p : stable u U) (x : Coker p) : res p p le_rfl x = x := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  exact congrArg (proj p) (show cut le_rfl f = f from values_ext (fun z => cut_eval le_rfl f z))

theorem res_comp (p : stable u U) (q : stable u V) (j : stable u W) (h : V ≤ U) (k : W ≤ V)
    (x : Coker p) : res q j k (res p q h x) = res p j (k.trans h) x := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  change proj j (cut k (cut h f)) = proj j (cut (k.trans h) f)
  exact congrArg (proj j) (values_ext fun z => by rw [cut_eval,cut_eval,cut_eval])

end ANNS.ChapterIII.Kazama
