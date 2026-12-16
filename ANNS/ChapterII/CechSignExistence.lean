module

public import ANNS.ChapterII.CechSignCompute

/-! # ANNS II.3.49, II.3.79 and A.1.5. Construction of the successive Čech primitives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechSign

universe u
open OrderedCech OrderedCech.Comparison
open Underlying
attribute [local instance] OrderedCech.has_ext enough ANNS.ChapterII.sections_additive
variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {M N : SheafOfModules.{u} R} {n : ℕ} (hu : iSup U = ⊤)

open HomologicalComplex
variable {K : CochainComplex (SheafOfModules.{u} R) ℕ}
  {a : M ⟶ K.X 0} (h : IsAcyclicResolution (Γ R) K a)


/-- Only the horizontal positive-degree groups in the resolution terms occur. -/
def RowsExact (K : CochainComplex (SheafOfModules.{u} R) ℕ) (U : ι → Opens X) : Prop :=
  ∀ (i n : ℕ), Subsingleton (Hc (ab (K.X i)) U (n+1))

include hu in
theorem exists_steps (hr : RowsExact K U) (i j n : ℕ) (e : i+n=j)
    (z : C (K.cycles i) U (n+1)) (hz : d (ab (K.cycles i)) U (n+1) z = 0) :
    ∃ s, Steps K U i n (push U (K.iCycles i) (n+1) z) j s := by
  induction n generalizing i with
  | zero =>
    subst j
    have hm : d (ab (K.X i)) U 1 (push U (K.iCycles i) 1 z) = 0 := by
      unfold push
      rw [d_cm,hz,map_zero]
    obtain ⟨b,hb⟩ := (cl_zero_iff _ hm).mp ((hr i 0).elim _ _)
    obtain ⟨s,hs⟩ := (gluing _ U hu _ (step_closed z b hb)).exists
    refine ⟨s,Steps.last b hb ?_⟩
    erw [← push_aug (U := U) (K.iCycles (i+1)) s]
    exact (show push U (K.d i (i+1)) 0 b = push U (K.iCycles (i+1)) 0
        (push U (K.toCycles i (i+1)) 0 b) by rw [push_comp,toCycles_i]).trans
      (congrArg (push U (K.iCycles (i+1)) 0) hs.symm)
  | succ n ih =>
    have hm : d (ab (K.X i)) U (n+1+1) (push U (K.iCycles i) (n+1+1) z) = 0 := by
      unfold push
      rw [d_cm,hz,map_zero]
    obtain ⟨b,hb⟩ := (cl_zero_iff _ hm).mp ((hr i (n+1)).elim _ _)
    obtain ⟨s,hs⟩ := ih (i+1) (by omega) _ (step_closed z b hb)
    rw [push_comp,toCycles_i] at hs
    exact ⟨s,Steps.more b hb hs⟩

include hu h in
theorem exists_representative (hr : RowsExact K U)
    (z : C M U (n+1)) (hz : d (ab M) U (n+1) z = 0) :
    ∃ s, Steps K U 0 n (push U a (n+1) z) n s := by
  let f := (h.augmentation (Γ R)).hom
  have hz' : d (ab (K.cycles 0)) U (n+1) (push U f (n+1) z) = 0 := by
    unfold push
    rw [d_cm,hz,map_zero]
  obtain ⟨s,hs⟩ := exists_steps hu hr 0 n n (zero_add n) _ hz'
  rw [push_comp, ResolutionSign.augmentation_i] at hs
  exact ⟨s,hs⟩

open ResolutionSign

theorem degree_one (z : C M U 1) (hz : d (ab M) U 1 z = 0)
    (b : C (K.X 0) U 0) (hb : d (ab (K.X 0)) U 0 b = push U a 1 z)
    (s : (Γ R).obj (K.cycles 1))
    (hs : push U (K.d 0 1) 0 b = aug (K.X 1) U ((Γ R).map (K.iCycles 1) s)) :
    (canonical (Γ R) h 1).hom (via hu M 1 (cl z hz)) = -globalClass K 1 s := by
  rw [remark_A_1_5 hu h z hz s (.last b hb hs), show (0+1)*(0+1+1)/2 = 1 by rfl,
    pow_one,neg_one_smul]

theorem degree_two (z : C M U 2) (hz : d (ab M) U 2 z = 0)
    (f : C (K.X 0) U 1) (hf : d (ab (K.X 0)) U 1 f = push U a 2 z)
    (b : C (K.X 1) U 0) (hb : d (ab (K.X 1)) U 0 b = push U (K.d 0 1) 1 f)
    (s : (Γ R).obj (K.cycles 2))
    (hs : push U (K.d 1 2) 0 b = aug (K.X 2) U ((Γ R).map (K.iCycles 2) s)) :
    (canonical (Γ R) h 2).hom (via hu M 2 (cl z hz)) = -globalClass K 2 s := by
  rw [remark_A_1_5 hu h z hz s (.more f hf (.last b hb hs)),
    show (-1 : ℤ) ^ ((1+1)*(1+1+1)/2) = -1 by decide, neg_one_smul]

end ANNS.ChapterII.CechSign
