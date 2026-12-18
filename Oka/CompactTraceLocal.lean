module

public import Oka.CompactTraceSections

/-! Local representatives and local equality, adapted from ANNS II.3.115 (CompactTraceShrink, CompactTraceLocal). -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X]
variable {Z : Set X} {F G : AbSheaf X} {U V : Opens X} {W : Opens Z} {K L : Set Z}

theorem extend {U : Opens Z} {B : Opens X} (h : U ≤ tr Z B) :
    ∃ P : Opens X, P ≤ B ∧ tr Z P = U := by
  obtain ⟨D,hD,e⟩ := (isOpen_induced_iff (f := (Subtype.val : Z → X))).mp U.isOpen
  let W : Opens X := ⟨D,hD⟩
  have hw : tr Z W = U := SetLike.coe_injective e
  refine ⟨W ⊓ B,inf_le_right,?_⟩
  change tr Z W ⊓ tr Z B = U
  rw [hw,inf_eq_left.mpr h]

open TopCat.Presheaf

def CanLift (Z : Set X) (F : AbSheaf X) {W : Opens Z}
    (s : ASec (inv Z F) W) (U : Opens X) : Prop :=
  ∃ h : tr Z U ≤ W, ∃ t : ASec F U, onSec Z F U t = rr (inv Z F) h s

theorem canLift_bot (s : ASec (inv Z F) W) : CanLift Z F s ⊥ := by
  refine ⟨show tr Z ⊥ ≤ W from bot_le,0,?_⟩
  exact rr_eq (inv Z F) (fun _ : Empty => ⊥) (fun _ => bot_le)
    (by intro x hx; exact False.elim hx) _ _ (by intro e; cases e)

theorem local_lift (s : ASec (inv Z F) W) (z : Z) (hz : z ∈ W) :
    ∃ U : Opens X, z.val ∈ U ∧ CanLift Z F s U := by
  obtain ⟨a,ha⟩ := ((ConcreteCategory.isIso_iff_bijective (onStalk Z F z).hom).mp
    inferInstance).2 (germ (inv Z F).obj W z hz s)
  obtain ⟨B,hzB,t,rfl⟩ := exists_germ_eq F.obj a
  rw [onStalk_germ] at ha
  obtain ⟨D,hzD,i,j,he⟩ := germ_eq (inv Z F).obj z hzB hz _ _ ha
  obtain ⟨U,hU,rfl⟩ := extend (Z := Z) (B := B) i.le
  exact ⟨U,hzD,j.le,rr F hU t,(onSec_res Z F hU t).trans he⟩

theorem local_zero (s : ASec F U) (hs : onSec Z F U s = 0)
    (z : Z) (hz : z.val ∈ U) :
    ∃ D : Opens X, z.val ∈ D ∧ ∃ h : D ≤ U, rr F h s = 0 := by
  have he : germ F.obj U z.val hz s = germ F.obj U z.val hz 0 := by
    apply ((ConcreteCategory.isIso_iff_bijective (onStalk Z F z).hom).mp inferInstance).1
    rw [onStalk_germ,onStalk_germ,hs,map_zero (onSec Z F U)]
  obtain ⟨D,hd,i,j,e⟩ := germ_eq F.obj z.val hz hz _ _ he
  exact ⟨D,hd,i.le,e.trans (map_zero _)⟩

theorem zero_near_trace (s : ASec F U) (hs : onSec Z F U s = 0) :
    ∃ D : Opens X, tr Z U ≤ tr Z D ∧ ∃ h : D ≤ U, rr F h s = 0 := by
  let I := {D : Opens X // ∃ h : D ≤ U, rr F h s = 0}
  let V : I → Opens X := Subtype.val
  have h : iSup V ≤ U := iSup_le fun i ↦ i.property.choose
  refine ⟨iSup V,?_,h,?_⟩
  · intro z hz
    obtain ⟨D,hd,he⟩ := local_zero s hs z hz
    exact Opens.mem_iSup.mpr ⟨⟨D,he⟩,hd⟩
  · refine rr_eq F V (le_iSup V) (fun _ hx => Opens.mem_iSup.mp hx) _ _ ?_
    intro i
    obtain ⟨hl,he⟩ := i.property
    rw [rr_rr,map_zero]
    exact he
end Oka.Grauert.CompactTrace
