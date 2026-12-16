module

public import ANNS.ChapterII.CompactFrechetCenter
public import ANNS.ChapterII.CompactFrechetCofinal
public import ANNS.ChapterII.FlatExtensionZero

/-! # II.3.118. The cofinal countable Čech system computes sheaf cohomology

This uses all degrees of the trace lifting lemma. In positive degrees one
also lifts a primitive. Degree zero uses only local vanishing. No separation
or strictness of the topological cohomology quotients is assumed.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


variable {Z : Set X} {F : AbSheaf X} {U : ι → Opens X}

theorem vanish_zero [Trace.PointSeparated Z] [Finite ι] (hZ : IsCompact Z) (hu : Z ⊆ (iSup U : Opens X))
    (a : Hc F U 0) (ha : kappa _ 0 ((Trace.tr_cover_iff Z U).mpr hu)
      (Trace.onCoh Z F U 0 a) = 0) :
    ∃ (J : Type u) (_ : Finite J) (T : J → Opens X) (_ : Z ⊆ (iSup T : Opens X))
      (r : Refinement U T), onH F.obj r 0 a = 0 := by
  let h := (Trace.tr_cover_iff Z U).mpr hu
  have e : Trace.onCoh Z F U 0 a = 0 :=
    (bijective_zero (Trace.inv Z F) h).1 (ha.trans (map_zero _).symm)
  obtain ⟨c,hc,rfl⟩ := cl_surj a
  rw [Trace.cl_onC] at e
  have ez : Trace.onC Z F U 0 c = 0 := cl_zero_degree h _ _ e
  obtain ⟨T,ht,hr,hx⟩ := Trace.lemma_3_115_ii hZ hu c ez
  let r : Refinement U T := ⟨id,hr⟩
  refine ⟨ι,inferInstance,T,ht,r,?_⟩
  rw [cl_pull]
  exact (cl_eq_mk _ 0 _ (map_zero _) hx).trans (by
    have hzero := cl_sub (F := F) (U := T) (n := 0) 0 0 (map_zero _) (map_zero _)
    exact (cl_eq_mk _ _ _ _ (sub_self (0 : A F T 0)).symm).trans
      (hzero.trans (sub_self _)))

theorem vanish [Trace.PointSeparated Z] [Finite ι] (hZ : IsCompact Z) (hu : Z ⊆ (iSup U : Opens X))
    (a : Hc F U n) (ha : kappa _ n ((Trace.tr_cover_iff Z U).mpr hu)
      (Trace.onCoh Z F U n a) = 0) :
    ∃ (J : Type u) (_ : Finite J) (T : J → Opens X) (_ : Z ⊆ (iSup T : Opens X))
      (r : Refinement U T), onH F.obj r n a = 0 := by
  cases n with
  | zero => exact vanish_zero hZ hu a ha
  | succ n =>
    let : T2Space (TopCat.of Z) := Trace.space_T2 Z
    let : CompactSpace (TopCat.of Z) := isCompact_iff_compactSpace.mp hZ
    apply Trace.vanish_near hZ hu a
    apply (global_bijective (Trace.inv Z F) (n+1)).1
    rw [global_apply,map_zero]
    exact ha

theorem lift_finite [Trace.PointSeparated Z] (hZ : IsCompact Z) (z : Hs (Trace.inv Z F) n) :
    ∃ (J : Type u) (_ : Finite J) (U : J → Opens X) (hu : Z ⊆ (iSup U : Opens X))
      (a : Hc F U n), kappa _ n ((Trace.tr_cover_iff Z U).mpr hu)
        (Trace.onCoh Z F U n a) = z := by
  let : T2Space (TopCat.of Z) := Trace.space_T2 Z
  let : CompactSpace (TopCat.of Z) := isCompact_iff_compactSpace.mp hZ
  obtain ⟨w,rfl⟩ := (global_bijective (Trace.inv Z F) n).2 z
  obtain ⟨J,hJ,T,ht,a,rfl⟩ := Trace.global_onto hZ F n w
  exact ⟨J,hJ,T,ht,a,(global_apply _ _ _ _).symm⟩

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
