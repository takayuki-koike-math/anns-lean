module

public import Oka.GrauertCover
public import Oka.SupportExcision

/-! Two more Mayer–Vietoris implications for cochains of an injective resolution. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} R} {U V W T : Opens X} {K L E F : Set X} {n k : ℕ}
variable (J : InjectiveResolution M)

theorem split_cycle (hu : ExactOn J (U ⊔ V) (n+1))
    (x : Sec (term J (n+1)) (U ⊓ V)) (hx : action (d J (n+1)) _ x = 0) :
    ∃ (s : Sec (term J (n+1)) U) (t : Sec (term J (n+1)) V),
      action (d J (n+1)) _ s = 0 ∧ action (d J (n+1)) _ t = 0 ∧
      rst _ inf_le_left s - rst _ inf_le_right t = x := by
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  obtain ⟨a₀,ha⟩ := module_surj (term J (n+1)) i x
  let a : Sec (term J (n+1)) U := a₀
  change rst _ i a = x at ha
  let b := action (d J (n+1)) U a
  have he : rst _ i b = rst (term J (n+2)) j 0 := by
    unfold b
    rw [← action_res,ha,hx,rst_zero]
  obtain ⟨y,hy,hy'⟩ := glue_two (under (term J (n+2))) b 0 he
  change rst (term J (n+2)) le_sup_left y = b at hy
  change rst (term J (n+2)) le_sup_right y = 0 at hy'
  have hh : action (d J (n+2)) _ y = 0 := by
    refine eq_two (under (term J (n+3))) _ _ ?_ ?_
    · change rst _ le_sup_left (action _ _ _) = rst _ (le_sup_left (b := V)) 0
      rw [← action_res,hy,rst_zero]
      exact action_null (J.cocomplex.d_comp_d (n+1) (n+2) (n+3)) a
    · change rst _ le_sup_right (action _ _ _) = rst _ (le_sup_right (a := U)) 0
      rw [← action_res,hy',map_zero,rst_zero]
  obtain ⟨c,hc⟩ := hu y hh
  refine ⟨a - rst _ le_sup_left c,-rst _ le_sup_right c,?_,?_,?_⟩
  · rw [map_sub,action_res,hc,hy,sub_self]
  · rw [map_neg,action_res,hc,hy',neg_zero]
  · change rst _ i (a - _) - rst _ j (-_) = _
    unfold rst res
    rw [map_sub,map_neg]
    change rst (term J (n+1)) i a - rst _ i (rst _ le_sup_left c) - -rst _ j (rst _ le_sup_right c) = _
    rw [ha,rst_rst,rst_rst,sub_neg_eq_add,sub_add_cancel]

theorem exact_inter (hU : ExactOn J U n) (hV : ExactOn J V n)
    (h : ExactOn J (U ⊔ V) (n+1)) : ExactOn J (U ⊓ V) n := by
  intro x hx
  obtain ⟨s,t,hs,ht,e⟩ := split_cycle J h x hx
  obtain ⟨a,ha⟩ := hU s hs
  obtain ⟨b,hb⟩ := hV t ht
  refine ⟨rst _ inf_le_left a - rst _ inf_le_right b,?_⟩
  rw [map_sub,action_res,action_res,ha,hb,e]
end Oka.Grauert.DimensionVanishing
