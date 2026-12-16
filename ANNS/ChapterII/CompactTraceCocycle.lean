module

public import ANNS.ChapterII.CompactTraceLift
public import ANNS.ChapterII.CechComparisonLimit

/-! # ANNS II.3.115(iii). Cocycles and the global Čech group -/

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

variable {Z : Set X} {F : AbSheaf X} {W : ι → Opens (TopCat.of Z)}

theorem pull_twice {U : ι → Opens X} {V : κ → Opens X}
    {τ : Type u} {D : τ → Opens X} (r : Refinement U V) (s : Refinement V D)
    (a : A F U n) : pull F.obj s n (pull F.obj r n a) = pull F.obj (r.comp s) n a := by
  funext t
  exact res_res F.obj (refine_le s t) (refine_le r (s.index ∘ t)) _

theorem lemma_3_115_iii [Trace.PointSeparated Z] (hZ : IsCompact Z) (hw : iSup W = ⊤)
    (c : A (inv Z F) W n) (hc : d (inv Z F) W n c = 0)
    (B : ι → Opens X) (hb : ∀ i, W i ≤ tr Z (B i)) :
    ∃ (J : Type u) (_ : Finite J) (U : J → Opens X) (_ : Z ⊆ (iSup U : Opens X))
      (r : Refinement W (tr Z ∘ U)), (∀ j, U j ≤ B (r.index j)) ∧
        ∃ a : A F U n, d F U n a = 0 ∧ onC Z F U n a = pull (inv Z F).obj r n c := by
  obtain ⟨J,hJ,V,hv,r,hr,a,ha⟩ := lemma_3_115_i hZ hw c B hb
  have hz : onC Z F V (n+1) (d F V n a) = 0 := by
    rw [← d_onC,ha,d_pull,hc,map_zero]
  obtain ⟨U,hu,hl,he⟩ := lemma_3_115_ii hZ hv _ hz
  let s : Refinement V U := ⟨id,hl⟩
  exact ⟨J,hJ,U,hu,r.comp (refine Z s),fun j ↦ (hl j).trans (hr j),pull F.obj s n a,
    (d_pull s a).trans he,by rw [onC_pull,ha,pull_twice]⟩

theorem lift_class [Trace.PointSeparated Z] (hZ : IsCompact Z) (hw : iSup W = ⊤)
    (z : Hc (inv Z F) W n) :
    ∃ (J : Type u) (_ : Finite J) (U : J → Opens X) (_ : Z ⊆ (iSup U : Opens X))
      (r : Refinement W (tr Z ∘ U)) (a : Hc F U n),
      onCoh Z F U n a = onH (inv Z F).obj r n z := by
  obtain ⟨c,hc,rfl⟩ := cl_surj z
  obtain ⟨J,hJ,U,hu,r,_,a,ha,e⟩ := lemma_3_115_iii hZ hw c hc (fun _ ↦ ⊤)
    (fun _ ↦ fun _ _ ↦ trivial)
  refine ⟨J,hJ,U,hu,r,cl a ha,?_⟩
  rw [cl_onC,cl_pull]
  exact cl_eq_mk _ _ _ _ e

theorem global_onto [Trace.PointSeparated Z] (hZ : IsCompact Z) (F : AbSheaf X)
    (n : ℕ) (z : Global (inv Z F) n) :
    ∃ (J : Type u) (_ : Finite J) (U : J → Opens X) (hu : Z ⊆ (iSup U : Opens X))
      (a : Hc F U n), leg (inv Z F).obj n ((tr_cover_iff Z U).mpr hu) (onCoh Z F U n a) = z := by
  obtain ⟨D,y,rfl⟩ := global_rep (inv Z F) n z
  obtain ⟨J,hJ,U,hu,r,a,e⟩ := lift_class hZ D.total y
  exact ⟨J,hJ,U,hu,a,by rw [e]; exact leg_apply _ _ _ _ r y⟩

end ANNS.ChapterII.OrderedCech.Comparison.Trace
