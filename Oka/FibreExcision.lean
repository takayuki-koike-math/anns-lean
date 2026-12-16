module

public import Oka.GrauertVanishing
public import Oka.CechLeray

/-! Excision for a sheaf carried by a closed subset, on representatives in any injective resolution. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Cartan Stein SiteSections Resolution Cech
variable (L : InjectiveResolution M) {q : ℕ}


def Supports (M : SheafOfModules.{0} R) (U : Opens Y) : Prop :=
  ∃ W : Opens Y, U ⊔ W = ⊤ ∧ ZeroOn M W

theorem Supports.mono (h : Supports M V) (i : V ≤ U) : Supports M U := by
  obtain ⟨W,hW,hw⟩ := h
  exact ⟨W,top_unique (hW ▸ (sup_le_sup_right i W) : ⊤ ≤ U ⊔ W),hw⟩

theorem ZeroOn.off (h : ZeroOn M W) (i : V ≤ W)
    (s : Sec (syz L q) V) : Boundary L q s := by
  cases q with
  | zero => exact h i s
  | succ q =>
    apply Resolution.surj L q _ s
    apply flasque_acyclic q
    constructor
    intro D E k
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro z
    refine ⟨0,?_⟩
    rw [map_zero]
    exact (h ((Open.up_le V (Y := E.unop)).trans i) z).symm

theorem ZeroOn.extend (h : ZeroOn M W) (i : V ≤ W)
    (s : Sec (syz L q) V) : ∃ t : Sec (syz L q) W, rst _ i t = s := by
  have hs := h.off L i s
  cases q with
  | zero => exact ⟨0,(rst_zero _ _).trans (show s = 0 from hs).symm⟩
  | succ q =>
    obtain ⟨a,ha⟩ := hs
    obtain ⟨z,hz⟩ := module_surj (term L q) i a
    change rst _ i z = a at hz
    exact ⟨action (proj L q) W z,by rw [← action_res,hz,ha]⟩

theorem Supports.extend (h : Supports M U) (s : Sec (syz L q) U) :
    ∃ t : Sec (syz L q) ⊤, rst _ le_top t = s := by
  obtain ⟨W,e,hw⟩ := h
  obtain ⟨w,ew⟩ := hw.extend L (inf_le_right (a := U)) (rst _ inf_le_left s)
  obtain ⟨t,ht,_⟩ := glue_two (under (syz L q)) s w ew.symm
  exact ⟨rst _ e.ge t,by rw [rst_rst]; exact ht⟩


theorem Supports.boundary (h : Supports M U) {s : Sec (syz L q) ⊤}
    (hs : Boundary L q (rst _ (le_top (a := U)) s)) : Boundary L q s := by
  obtain ⟨W,e,hw⟩ := h
  have eq {F : SheafOfModules.{0} R} {x y : Sec F ⊤}
      (hx : rst _ (le_top (a := U)) x = rst _ le_top y)
      (hy : rst _ (le_top (a := W)) x = rst _ le_top y) : x = y := by
    have hh : rst _ (le_top (a := U ⊔ W)) x = rst _ le_top y := by
      apply eq_two (under F)
      · change rst _ le_sup_left (rst _ _ _) = rst _ le_sup_left (rst _ _ _)
        rwa [rst_rst,rst_rst]
      · change rst _ le_sup_right (rst _ _ _) = rst _ le_sup_right (rst _ _ _)
        rwa [rst_rst,rst_rst]
    simpa only [rst_rst,rst_id] using congrArg (rst F e.ge) hh
  have hb := hw.off L le_rfl (rst _ le_top s)
  cases q with
  | zero => exact eq (by rw [rst_zero]; exact hs) (by rw [rst_zero]; exact hb)
  | succ q =>
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb⟩ := hb
    let i : U ⊓ W ≤ U := inf_le_left
    let j : U ⊓ W ≤ W := inf_le_right
    obtain ⟨c,hc⟩ := inc_lift L q (rst _ i a - rst _ j b) (by
      rw [map_sub,action_res,action_res,ha,hb,rst_rst,rst_rst,sub_self])
    obtain ⟨w,ew⟩ := hw.extend L j c
    let b' := b + action (inc L q) W w
    have he : rst _ i a = rst _ j b' := by
      unfold b' rst SiteSections.res
      rw [map_add]
      change _ = rst _ j b + rst _ j (action _ _ _)
      rw [← action_res,ew,hc,add_sub_cancel]
    obtain ⟨z,hu,hv⟩ := glue_two (under (term L q)) a b' he
    change rst _ le_sup_left z = a at hu
    change rst _ le_sup_right z = b' at hv
    refine ⟨rst _ e.ge z,eq ?_ ?_⟩
    · rw [← action_res,rst_rst,hu,ha]
    · rw [← action_res,rst_rst,hv]
      unfold b'
      rw [map_add,action_null (show inc L q ≫ proj L q = 0 from (row L q).zero),add_zero,hb]

end Oka.Grauert
