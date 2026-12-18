module

public import Oka.GrauertCover

/-! Mayer–Vietoris in degree one from additive splitting of sections on the intersection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Resolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Cartan
open Stein SiteSections
variable (J₀ : InjectiveResolution M)


theorem initial_exact (x : Sec (term J₀ 0) U) (h : action (d J₀ 0) U x = 0) :
    ∃ a : Sec M U, action (inc J₀ 0) U a = x := by
  let u := kernel.lift (d J₀ 0) (inc J₀ 0) (inc_d J₀ 0)
  have he : Epi u := (ShortComplex.exact_iff_epi_kernel_lift _).mp (inc_exact J₀ 0)
  have hfac : u ≫ kernel.ι (d J₀ 0) = inc J₀ 0 := kernel.lift_ι _ _ _
  have hm : Mono u := mono_of_mono_fac hfac
  let _ := isIso_of_mono_of_epi u
  obtain ⟨t,ht⟩ := exists_kernelSection (d J₀ 0) U x h
  refine ⟨action (inv u) U t,?_⟩
  rw [action_comp,← hfac,IsIso.inv_hom_id_assoc,ht]

def Splits (M : SheafOfModules.{0} R) (U V : Opens Y) : Prop :=
  ∀ x : Sec M (U ⊓ V), ∃ (s : Sec M U) (t : Sec M V),
    rst M inf_le_left s - rst M inf_le_right t = x

theorem exact_one (hU : ExactOn J₀ U 0) (hV : ExactOn J₀ V 0)
    (hs : Splits M U V) : ExactOn J₀ (U ⊔ V) 0 := by
  intro x hx
  obtain ⟨a,ha⟩ := hU (rst _ le_sup_left x) (by rw [action_res,hx,rst_zero])
  obtain ⟨b,hb⟩ := hV (rst _ le_sup_right x) (by rw [action_res,hx,rst_zero])
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  obtain ⟨c,hc⟩ := initial_exact J₀ (rst _ i a - rst _ j b)
    (by rw [map_sub,action_res,action_res,ha,hb,rst_rst,rst_rst,sub_self])
  obtain ⟨s,t,he⟩ := hs c
  let m : M ⟶ term J₀ 0 := inc J₀ 0
  have hn : m ≫ d J₀ 0 = 0 := inc_d J₀ 0
  change action m _ c = _ at hc
  let a' := a - action m U s
  let b' := b - action m V t
  have h' : rst _ i a' = rst _ j b' := by
    rw [← he,map_sub,action_res,action_res] at hc
    change rst _ i (a - _) = rst _ j (b - _)
    unfold rst res
    rw [map_sub,map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr
      ((sub_eq_sub_iff_add_eq_add.mp hc.symm).trans (add_comm _ _))
  obtain ⟨y,hy,hy'⟩ := glue_two (under (term J₀ 0)) a' b' h'
  change rst (term J₀ 0) le_sup_left y = a' at hy
  change rst (term J₀ 0) le_sup_right y = b' at hy'
  refine ⟨y,eq_two (under (term J₀ 1)) _ _ ?_ ?_⟩
  · change rst _ le_sup_left (action _ _ _) = rst _ (le_sup_left (b := V)) x
    rw [← action_res,hy]
    unfold a'
    rw [map_sub,action_null hn,sub_zero,ha]
  · change rst _ le_sup_right (action _ _ _) = rst _ (le_sup_right (a := U)) x
    rw [← action_res,hy']
    unfold b'
    rw [map_sub,action_null hn,sub_zero,hb]

end Oka.Grauert.Resolution
