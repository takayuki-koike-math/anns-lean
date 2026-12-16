module

public import ANNS.ChapterII.CompactNeighborhoodEquality
public import ANNS.ChapterII.CechDerivedBoundary

/-! # ANNS II.3.118. An ambient class computes all restrictions to subspaces -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Along

variable {F : AbSheaf X} {Z : Set X}

open Trace
variable {U : ι → Opens X} {V : κ → Opens X} {G : AbSheaf X} {n : ℕ}
attribute [local instance] left right additive

def result (U : ι → Opens X) (h : Z ⊆ (iSup U : Opens X)) (z : Hc F U n) :
    Hs (Trace.inv Z F) n :=
  kappa (Trace.inv Z F) n ((tr_cover_iff Z U).mpr h) (onCoh Z F U n z)

def Represents (z : Hc F U n) (x : ambient F (iSup U) n) : Prop :=
  ∀ (Z : Set X) (h : Z ⊆ (iSup U : Opens X)), theta h F n x = result U h z

theorem represents_zero (z : Hc F U 0) : ∃ x, Represents z x := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' F U (iSup U) (fun i ↦ homOfLE (le_iSup U i))
    le_rfl _ ((compatible_iff F U a).mp ha)
  refine ⟨Ext.mk₀ ((sectionsEquiv (iSup U) F).symm s),?_⟩
  intro Z h
  let E := Trace.inv Z F
  let B := tr Z ∘ U
  have hb := (tr_cover_iff Z U).mpr h
  let t := restrictTop Z F (iSup U) h s
  have he : onC Z F U 0 a = augmentation E B t := by
    funext v
    have hv : meet U v ≤ U (v 0) := fun _ H ↦ H 0
    have h0 : res F.obj (le_iSup U (v 0)) s = point F.obj U a (v 0) le_rfl := hs _
    have hd := congrArg (res F.obj hv) h0
    rw [res_res,point_res] at hd
    have ee := hd.trans ((part_congr F.obj U a (hr := le_refl (meet U v))
      (by funext i; fin_cases i; rfl)).trans (res_id _ _))
    rw [onC_apply,← ee,onSec_res]
    change _ = res E.obj (le_top : meet B v ≤ ⊤) t
    unfold t restrictTop
    rw [AddMonoidHom.comp_apply,res_res]
    rfl
  rw [theta_mk,Equiv.apply_symm_apply,result,cl_onC]
  have ea := augmentation_closed E B t
  rw [cl_eq_mk _ _ _ ea he,← aug_rep hb,kappa_zero]
  have h0 := ConcreteCategory.congr_hom
    (Iso.hom_inv_id_assoc (sectionsIso E hb) (sheafZero E).inv) t
  rw [ConcreteCategory.comp_apply] at h0
  exact h0.symm

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
