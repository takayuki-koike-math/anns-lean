module

public import ANNS.ChapterII.CompactTraceCocycle

/-! # ANNS II.3.112 and II.3.117, pp. 322–323. Killing a class after shrinking

An ambient family need only cover the compact subset. No Leray hypothesis is
needed for this statement about Čech classes, in every positive degree.
-/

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

variable {Z : Set X} {F : AbSheaf X} {U : ι → Opens X}

theorem vanish_near [Trace.PointSeparated Z] (hZ : IsCompact Z) (hu : Z ⊆ (iSup U : Opens X))
    (z : Hc F U (n+1))
    (hz : leg (inv Z F).obj (n+1) ((tr_cover_iff Z U).mpr hu) (onCoh Z F U (n+1) z) = 0) :
    ∃ (J : Type u) (_ : Finite J) (V : J → Opens X) (_ : Z ⊆ (iSup V : Opens X))
      (r : Refinement U V), onH F.obj r (n+1) z = 0 := by
  obtain ⟨D,b,he⟩ := global_zero_refine (inv Z F) _ _ _ hz
  obtain ⟨c,hc,rfl⟩ := cl_surj z
  rw [cl_onC,cl_pull] at he
  obtain ⟨a,ha⟩ := (cl_zero_iff _ _).mp he
  obtain ⟨J,hJ,T,hT,r,s,hs,w,hw⟩ := lift_refining hZ D.total a b
  have e : onC Z F T (n+1) (pull F.obj s (n+1) c - d F T n w) = 0 := by
    rw [map_sub,onC_pull,← d_onC,hw,d_pull,ha,pull_twice,sub_eq_zero]
    have ee : refine Z s = b.comp r := by
      obtain ⟨p,hp⟩ := s
      change p = b.index ∘ r.index at hs
      subst p
      rfl
    rw [ee]
  obtain ⟨V,hv,hvt,ev⟩ := lemma_3_115_ii hZ hT _ e
  let p : Refinement T V := ⟨id,hvt⟩
  refine ⟨_,hJ,V,hv,s.comp p,?_⟩
  rw [cl_pull,cl_zero_iff]
  refine ⟨pull F.obj p n w,?_⟩
  rw [map_sub,sub_eq_zero,pull_twice] at ev
  rw [d_pull]
  exact ev.symm

end ANNS.ChapterII.OrderedCech.Comparison.Trace
