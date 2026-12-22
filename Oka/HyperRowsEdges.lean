module

public import Oka.HyperLongTransport

/-! The edge terms in two rows. The lower row is a cokernel and the upper row is a kernel of the d₂ differential. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper.Pages
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 130000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (E : E₂CohomologicalSpectralSequence D)

abbrev bottom (p : ℕ) := (E.page 2).X ((p : ℤ)+1,0)
abbrev upper (p : ℕ) := (E.page 2).X ((p : ℤ),1)

abbrev cross (p : ℕ) : upper E p ⟶ bottom E (p+1) :=
  outgoing E 2 le_rfl p 1

variable {E} {A : D}
variable (t : ∀ i j : ℤ, j < 0 ∨ 1 < j → IsZero ((E.page 2).X (i,j)))

def upperGr (p : ℕ) (c : Convergence E 0 ((p : ℤ)+1) A) :
    c.gr 1 ≅ kernel (cross E p) := by
  have d := rows E (s := 3) (l := 0) (u := 1) (by omega) t
  have e := graded 1 c (by decide : (2 : ℤ) ≤ 3) (d _ _)
  rw [show (p : ℤ)+1-1 = p by omega] at e
  exact e.symm ≪≫ nextKernel E 2 le_rfl p 1 ((t _ _ (by omega)).eq_of_src _ _)

def bottomGr (p : ℕ) (c : Convergence E 0 ((p : ℤ)+2) A) :
    c.obj 1 ≅ cokernel (cross E p) := by
  have d := rows E (s := 3) (l := 0) (u := 1) (by omega) t
  have e := graded 0 c (by decide : (2 : ℤ) ≤ 3) (d _ _)
  rw [sub_zero] at e
  have v := nextCokernel E 2 le_rfl (p+2) 0 ((t _ _ (by omega)).eq_of_tgt _ _)
  unfold incoming at v
  rw [show (p : ℤ)+2-2 = p by omega] at v
  exact startIso c ≪≫ e.symm ≪≫ v

def lastStage {n : ℤ} (c : Convergence E 0 n A) : c.obj 2 ≅ A :=
  let _ := late c 2 (fun j l => t _ _ (Or.inr (by omega)))
  asIso (c.emb 2)
end Oka.Grauert.Hyper.Pages
