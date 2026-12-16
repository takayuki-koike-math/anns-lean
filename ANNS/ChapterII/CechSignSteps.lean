module

public import ANNS.ChapterII.CechSignClass

/-! # ANNS II.3.49, II.3.79 and A.1.5. The equations of descent on an arbitrary cover. -/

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

/-- The successive equations of A.1.5 in Čech cochains with values in the
terms of K. The first index is the degree in K. The second is one less than
the Čech degree. The last two arguments record the final global cycle. -/
inductive Steps (K : CochainComplex (SheafOfModules.{u} R) ℕ) (U : ι → Opens X) :
    ∀ (i n : ℕ), C (K.X i) U (n+1) → ∀ j, (Γ R).obj (K.cycles (j+1)) → Prop where
  | last {i : ℕ} {v : C (K.X i) U 1} (b : C (K.X i) U 0)
      {s : (Γ R).obj (K.cycles (i+1))}
      (hb : d (ab (K.X i)) U 0 b = v)
      (hs : push U (K.d i (i+1)) 0 b =
        aug (K.X (i+1)) U ((Γ R).map (K.iCycles (i+1)) s)) :
      Steps K U i 0 v i s
  | more {i n j : ℕ} {v : C (K.X i) U (n+1+1)}
      (b : C (K.X i) U (n+1)) {s : (Γ R).obj (K.cycles (j+1))}
      (hb : d (ab (K.X i)) U (n+1) b = v)
      (hnext : Steps K U (i+1) n (push U (K.d i (i+1)) (n+1) b) j s) :
      Steps K U i (n+1) v j s

theorem step_closed {i : ℕ} (z : C (K.cycles i) U (n+1))
    (b : C (K.X i) U n)
    (hb : d (ab (K.X i)) U n b = push U (K.iCycles i) (n+1) z) :
    d (ab (K.cycles (i+1))) U n (push U (K.toCycles i (i+1)) n b) = 0 :=
  shift_closed (T := (ResolutionCycles.row K i).map (forgetAb R)) b z hb

theorem via_row {i : ℕ} (he : K.ExactAt (i+1))
    (z : C (K.cycles i) U (n+1)) (hz : d (ab (K.cycles i)) U (n+1) z = 0)
    (b : C (K.X i) U n) (hb : d (ab (K.X i)) U n b = push U (K.iCycles i) (n+1) z) :
    via hu (K.cycles i) (n+1) (cl z hz) =
      derivedBoundary (Γ R) (ResolutionCycles.row_shortExact K i he) n
        (via hu (K.cycles (i+1)) n (cl _ (step_closed z b hb))) :=
  via_shift hu (ResolutionCycles.row_shortExact K i he) z hz b hb

theorem push_last {i : ℕ} (b : C (K.X i) U 0) (s : (Γ R).obj (K.cycles (i+1)))
    (e : push U (K.d i (i+1)) 0 b = aug (K.X (i+1)) U ((Γ R).map (K.iCycles (i+1)) s)) :
    push U (K.toCycles i (i+1)) 0 b = aug (K.cycles (i+1)) U s := by
  apply push_mono U (K.iCycles (i+1)) 0
  rw [push_comp, toCycles_i, push_aug,e]

theorem via_last {i : ℕ} (he : K.ExactAt (i+1))
    (z : C (K.cycles i) U 1) (hz : d (ab (K.cycles i)) U 1 z = 0)
    (b : C (K.X i) U 0) (hb : d (ab (K.X i)) U 0 b = push U (K.iCycles i) 1 z)
    (s : (Γ R).obj (K.cycles (i+1)))
    (e : push U (K.d i (i+1)) 0 b = aug (K.X (i+1)) U ((Γ R).map (K.iCycles (i+1)) s)) :
    via hu (K.cycles i) 1 (cl z hz) =
      connectingZero (Γ R) (ResolutionCycles.row_shortExact K i he) s := by
  rw [via_row hu he z hz b hb]
  have hc : cl _ (step_closed z b hb) =
      cl (aug (K.cycles (i+1)) U s) (augmentation_closed _ _ _) := by
    congr 1
    exact push_last b s e
  rw [hc, via_zero]
  rfl

end ANNS.ChapterII.CechSign
