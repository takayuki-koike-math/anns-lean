module

public import ANNS.ChapterII.CechSignSteps

/-! # ANNS II.3.49, II.3.79 and A.1.5. Unsigned dimension shift on Čech representatives. -/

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

open ResolutionCycles ResolutionSign

def globalClass (K : CochainComplex (SheafOfModules.{u} R) ℕ) (q : ℕ)
    (s : (Γ R).obj (K.cycles q)) : (applied (Γ R) K).homology q :=
  (applied (Γ R) K).homologyπ q ((cyclesComparison (Γ R) K q).hom s)

theorem unsigned_base (i : ℕ) (s : (Γ R).obj (K.cycles (i+1))) :
    unsigned (Γ R) h 0 i i rfl (connectingZero (Γ R) (row_shortExact K i (h.exact i)) s) =
      globalClass K (i+1) s := by
  have e := unsigned_zero (Γ R) h i
  have ee := congrArg ((cyclesComparison (Γ R) K (i+1)).hom ≫ ·) e
  unfold ResolutionCycles.connecting at ee
  rw [← Category.assoc,← Category.assoc,Iso.hom_inv_id, Category.id_comp] at ee
  exact ConcreteCategory.congr_hom ee s

theorem Steps.compute {i n : ℕ} {v : C (K.X i) U (n+1)}
    {j : ℕ} {s : (Γ R).obj (K.cycles (j+1))} (st : Steps K U i n v j s)
    (e : i+n=j) (z : C (K.cycles i) U (n+1))
    (hz : d (ab (K.cycles i)) U (n+1) z = 0) (hv : v = push U (K.iCycles i) (n+1) z) :
    unsigned (Γ R) h n i j e (via hu (K.cycles i) (n+1) (cl z hz)) =
      globalClass K (j+1) s := by
  induction st with
  | @last i v b s hb he =>
    rw [via_last hu (h.exact i) z hz b (hb.trans hv) s he, unsigned_base]
  | @more i n j v b s hb _ ih =>
    have h' := hb.trans hv
    have hr := ih (by omega) _ (step_closed z b h') (by rw [push_comp, toCycles_i])
    rw [via_row hu (h.exact i) z hz b h']
    exact (ConcreteCategory.congr_hom (unsigned_succ (Γ R) h n i j e)
      (via hu _ _ (cl _ (step_closed z b h')))).trans hr

theorem compute_unsigned (z : C M U (n+1)) (hz : d (ab M) U (n+1) z = 0)
    (s : (Γ R).obj (K.cycles (n+1)))
    (st : Steps K U 0 n (push U a (n+1) z) n s) :
    (proposition_3_49 (Γ R) h (n+1)).hom (via hu M (n+1) (cl z hz)) = globalClass K (n+1) s := by
  let f := (h.augmentation (Γ R)).hom
  change unsigned (Γ R) h n 0 n (zero_add n) ((D R (n+1)).map f (via hu M (n+1) (cl z hz))) = _
  rw [← via_natural hu f,cl_cm]
  apply st.compute hu h
  rw [push_comp, augmentation_i]

theorem zsmul_apply {A : Type u} [Ring A] {Y Z : ModuleCat.{u} A}
    (f : Y ⟶ Z) (m : ℤ) (x : Y) : (m • f) x = m • f x := by
  let g : (Y ⟶ Z) →+ Z := { toFun := fun l ↦ l x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact map_zsmul g m f

/-- A.1.5 with the actual Čech comparison and the actual derived functor.
The hypotheses on the cochains are precisely the successive lifting equations. -/
theorem remark_A_1_5 (z : C M U (n+1)) (hz : d (ab M) U (n+1) z = 0)
    (s : (Γ R).obj (K.cycles (n+1)))
    (st : Steps K U 0 n (push U a (n+1) z) n s) :
    (canonical (Γ R) h (n+1)).hom (via hu M (n+1) (cl z hz)) =
      (-1 : ℤ) ^ ((n+1)*(n+1+1)/2) • globalClass K (n+1) s := by
  change (sign (n+1) • (proposition_3_49 (Γ R) h (n+1)).hom) _ = _
  rw [zsmul_apply,compute_unsigned hu h z hz s st]
  rfl

include h hu in
theorem Steps.independent {z : C M U (n+1)} (hz : d (ab M) U (n+1) z = 0)
    {s t : (Γ R).obj (K.cycles (n+1))}
    (st : Steps K U 0 n (push U a (n+1) z) n s)
    (st' : Steps K U 0 n (push U a (n+1) z) n t) :
    globalClass K (n+1) s = globalClass K (n+1) t :=
  (compute_unsigned hu h z hz s st).symm.trans (compute_unsigned hu h z hz t st')

end ANNS.ChapterII.CechSign
