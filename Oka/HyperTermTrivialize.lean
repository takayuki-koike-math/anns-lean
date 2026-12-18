module

public import Oka.HyperTermDifferential

/-! Given transitions between successive integers, choose one compatible system of identifications over the entire integer line. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
universe v u
variable {E : Type u} [Category.{v} E]
variable (A : ℤ → E) (u : ∀ {i j : ℤ}, i+1 = j → (A i ≅ A j))

def forward : ∀ k : ℕ, A (k : ℤ) ≅ A 0
  | 0 => Iso.refl _
  | k+1 => (u (i := (k:ℤ)) (by omega)).symm ≪≫ forward k

def backward : ∀ k : ℕ, A (-(k : ℤ)) ≅ A 0
  | 0 => Iso.refl _
  | k+1 => u (j := -(k:ℤ)) (by omega) ≪≫ backward k

def line : ∀ p : ℤ, A p ≅ A 0
  | .ofNat k => forward A u k
  | .negSucc k => backward A u (k+1)

theorem line_step {p p' : ℤ} (e : p+1 = p') :
    u e ≪≫ line A u p' = line A u p := by
  subst p'
  cases p with
  | ofNat k =>
    change u _ ≪≫ forward A u (k+1) = forward A u k
    rw [forward]
    ext
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
  | negSucc k =>
    cases k with
    | zero =>
      change u _ ≪≫ forward A u 0 = backward A u 1
      rw [backward,forward,backward]
      rfl
    | succ k =>
      change u _ ≪≫ backward A u (k+1) = backward A u (k+1+1)
      rfl
end Oka.Grauert.Hyper.Terms
