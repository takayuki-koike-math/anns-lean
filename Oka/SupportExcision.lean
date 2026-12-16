module

public import Oka.ModuleSupport

/-! Excision on every open set for syzygies and boundaries. Only the support inside the open needs to be covered. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {U V W : Opens X} {p : X}
open Cartan SiteSections Resolution Cech
variable (J : InjectiveResolution M) {q : ℕ}



theorem Carries.restrict (h : Carries M U V) : Carries M U (U ⊓ V) :=
  fun x hx hs => ⟨hx,h x hx hs⟩

theorem Carries.split (h : Carries M U V) (i : V ≤ U) :
    ∃ W : Opens X, V ⊔ W = U ∧ ZeroOn M W := by
  refine ⟨U ⊓ offSupport M,le_antisymm (sup_le i inf_le_left) ?_,
    zeroOn_iff.mpr inf_le_right⟩
  exact h.union.trans (sup_le_sup_right inf_le_right _)

theorem Carries.extend (h : Carries M U V) (i : V ≤ U) (s : Sec (syz J q) V) :
    ∃ t : Sec (syz J q) U, rst _ i t = s := by
  obtain ⟨W,rfl,hw⟩ := h.split i
  obtain ⟨w,ew⟩ := hw.extend J (inf_le_right (a := V)) (rst _ inf_le_left s)
  obtain ⟨t,ht,_⟩ := glue_two (under (syz J q)) s w ew.symm
  exact ⟨t,ht⟩

theorem Carries.boundary (h : Carries M U V) (i : V ≤ U) {s : Sec (syz J q) U}
    (hs : Boundary J q (rst _ i s)) : Boundary J q s := by
  obtain ⟨W,rfl,hw⟩ := h.split i
  have hb := hw.off J le_rfl (rst _ le_sup_right s)
  cases q with
  | zero =>
    apply eq_two (under M)
    · exact (show rst M i s = 0 from hs).trans (rst_zero M _).symm
    · exact (show rst M le_sup_right s = 0 from hb).trans (rst_zero M _).symm
  | succ q =>
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb⟩ := hb
    let k : V ⊓ W ≤ V := inf_le_left
    let j : V ⊓ W ≤ W := inf_le_right
    obtain ⟨c,hc⟩ := inc_lift J q (rst _ k a - rst _ j b) (by
      rw [map_sub,action_res,action_res,ha,hb,rst_rst,rst_rst,sub_self])
    obtain ⟨w,ew⟩ := hw.extend J j c
    let b' := b + action (inc J q) W w
    have he : rst _ k a = rst _ j b' := by
      unfold b' rst SiteSections.res
      rw [map_add]
      change _ = rst _ j b + rst _ j (action _ _ _)
      rw [← action_res,ew,hc,add_sub_cancel]
    obtain ⟨z,hu,hv⟩ := glue_two (under (term J q)) a b' he
    change rst _ le_sup_left z = a at hu
    change rst _ le_sup_right z = b' at hv
    refine ⟨z,?_⟩
    apply eq_two (under (syz J (q+1)))
    · change rst _ le_sup_left (action _ _ z) = rst _ le_sup_left s
      rw [← action_res,hu,ha]
    · change rst _ le_sup_right (action _ _ z) = rst _ le_sup_right s
      rw [← action_res,hv]
      unfold b'
      rw [map_add,action_null (show inc J q ≫ proj J q = 0 from (row J q).zero),add_zero,hb]

theorem Carries.exact (h : Carries M U V) (i : V ≤ U) (he : ExactOn J V q) :
    ExactOn J U q := by
  intro x hx
  obtain ⟨z,hz⟩ := inc_of_cycle J (q+1) x hx
  obtain ⟨y,hy⟩ := he (rst _ i x) (by rw [action_res,hx,rst_zero])
  have hb : Boundary J (q+1) (rst _ i z) := by
    refine ⟨y,Cech.inj (inc_mono J _) _ ?_⟩
    rw [action_comp,proj_inc,hy,action_res,hz]
  obtain ⟨w,hw⟩ := h.boundary J i hb
  exact ⟨w,by rw [← proj_inc,← action_comp,hw,hz]⟩

end Oka.Grauert
