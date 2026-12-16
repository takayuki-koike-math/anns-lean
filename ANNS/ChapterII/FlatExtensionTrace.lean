module

public import ANNS.ChapterII.FlatExtensionZero

/-! # II.3.112–117. Equality on a compact subset and a common finite refinement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable {Z : Set X} {F : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X}

abbrev toGlobal (Z : Set X) (F : AbSheaf X) (n : ℕ) (hu : Z ⊆ (iSup U : Opens X)) :=
  forgetZ.map (onCoh Z F U n) ≫ leg (inv Z F).obj n ((tr_cover_iff Z U).mpr hu)

theorem toGlobal_refine (hu : Z ⊆ (iSup U : Opens X)) (hv : Z ⊆ (iSup V : Opens X))
    (r : Refinement U V) (z : Hc F U n) :
    toGlobal Z F n hv (onH F.obj r n z) = toGlobal Z F n hu z := by
  change leg (inv Z F).obj n ((tr_cover_iff Z V).mpr hv) (onCoh Z F V n (onH F.obj r n z)) =
    leg (inv Z F).obj n ((tr_cover_iff Z U).mpr hu) (onCoh Z F U n z)
  rw [onCoh_pull]
  exact leg_apply (inv Z F) n ((tr_cover_iff Z U).mpr hu) ((tr_cover_iff Z V).mpr hv)
    (refine Z r) (onCoh Z F U n z)

theorem equal_near_iff [T3Space X] (hZ : IsCompact Z) (hu : Z ⊆ (iSup U : Opens X))
    (hv : Z ⊆ (iSup V : Opens X)) (a : Hc F U (n+1)) (b : Hc F V (n+1)) :
    toGlobal Z F (n+1) hu a = toGlobal Z F (n+1) hv b ↔
      ∃ (J : Type u) (_ : Finite J) (T : J → Opens X) (_ : Z ⊆ (iSup T : Opens X))
        (r : Refinement U T) (s : Refinement V T),
        onH F.obj r (n+1) a = onH F.obj s (n+1) b := by
  constructor
  · intro h
    let D := fun p : ι × κ ↦ U p.1 ⊓ V p.2
    have hd : Z ⊆ (iSup D : Opens X) := by
      intro x hx
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hu hx)
      obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (hv hx)
      exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩
    let l : Refinement U D := ⟨Prod.fst,fun _ ↦ inf_le_left⟩
    let r : Refinement V D := ⟨Prod.snd,fun _ ↦ inf_le_right⟩
    let z := onH F.obj l (n+1) a - onH F.obj r (n+1) b
    have hz : toGlobal Z F (n+1) hd z = 0 := by
      unfold z
      rw [map_sub,toGlobal_refine hu,toGlobal_refine hv,h,sub_self]
    obtain ⟨J,hJ,T,ht,p,e⟩ := vanish_near hZ hd z hz
    refine ⟨J,hJ,T,ht,l.comp p,r.comp p,?_⟩
    unfold z at e
    rw [map_sub,sub_eq_zero] at e
    rw [onH_comp,onH_comp]
    exact e
  · rintro ⟨J,_,T,ht,r,s,e⟩
    rw [← toGlobal_refine hu ht r,← toGlobal_refine hv ht s,e]

end ANNS.ChapterII.OrderedCech.Comparison.Trace
