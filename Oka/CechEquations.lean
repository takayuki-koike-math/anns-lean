module

public import Oka.CechFaces

/-! Finite expressions for both cocycles and boundaries. In degree zero the
incoming differential is zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Blocks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cech Montel
open Compact (Inside scalar ev_scalar)
open scoped Pointwise
variable {X I : Type} [TopologicalSpace X] {A : Functions X} {l : List I}
variable {M : SheafOfModules.{0} A.R}
variable {Ω Λ Γ Δ : I → Opens X} {n q : ℕ}
variable (sm : Smooth A)
variable {P Q : Layout l}
variable {Ξ Ψ : I → Opens X}
open Form


def incoming (x : Co M Ω ⊤ l q) := if q = 0 then (0 : Co M Ω ⊤ l (q+1)) else δ x

namespace Basis
variable (B : Basis Ξ M l n)
def faces (t : Pick l (n+1)) := (Faces.exists_faces M t).some
abbrev terms (t : Pick l (n+1)) := Σ j : (faces (M := M) t).J,
  B.J ((faces (M := M) t).face j)
def index (t : Pick l (n+1)) (u : B.terms t) : B.slots.ι :=
  ⟨(faces (M := M) t).face u.1,u.2⟩
theorem within (Ω : I → Opens X) (t : Pick l (n+1)) (u : B.terms t) :
    region Ω t ≤ dom B.slots Ω (B.index t u) := (faces (M := M) t).le Ω ⊤ u.1
def cols (t : Pick l (n+1)) (u : B.terms t) : Sec M (region Ξ t) :=
  let f := faces (M := M) t
  f.sign u.1 • rst M (f.le Ξ ⊤ u.1) (B.g (f.face u.1) u.2)
def input (a : Vec A B.slots Ω) (t : Pick l (n+1)) (u : B.terms t) :=
  ρ A.R (B.within Ω t u) (a (B.index t u))

theorem formula (i : Ω ≤ Ξ) (a : Vec A B.slots Ω) (t : Pick l (n+1)) :
    lin (B.cols t) (mono i le_rfl t) (B.input a t) = δ (B.out i a) t := by
  let f := faces (M := M) t
  rw [f.formula,lin,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change _ = f.sign j • rst M (f.le Ω ⊤ j) (lin (B.g (f.face j)) _ _)
  rw [lin_cut,lin,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change ρ A.R (f.le Ω ⊤ j) (a ⟨f.face j,u⟩) •
    rst M (mono i le_rfl t) (f.sign j • rst M (f.le Ξ ⊤ j) (B.g (f.face j) u)) = _
  have hz (z : Sec M (region Ξ t)) : rst M (mono i le_rfl t) (f.sign j • z) =
      f.sign j • rst M (mono i le_rfl t) z :=
    map_zsmul (Cartan.rr (under M) (mono i le_rfl t)) _ _
  rw [hz,rst_rst]
  exact smul_comm _ _ _

def cycleForm : Form Ξ M B.slots B.slots (n+1) where
  K := B.terms
  f _ := inferInstance
  loc t u := .inl (B.index t u)
  le Ω := B.within Ω
  col := B.cols

theorem cycle_eval (i : Ω ≤ Ξ) (a b : Vec A B.slots Ω) :
    B.cycleForm.compute i (pair a b) = δ (B.out i a) := funext (B.formula i a)

variable (L : Basis Ξ M l (n+1))

def boundaryForm : Form Ξ M L.slots B.slots (n+1) where
  K t := L.J t ⊕ B.terms t
  f _ := inferInstance
  loc t := Sum.elim (fun j => .inl ⟨t,j⟩) (fun u => .inr (B.index t u))
  le := by
    intro Ω t j
    cases j with
    | inl => exact le_rfl
    | inr u => exact B.within Ω t u
  col t := Sum.elim (L.g t) (fun u => if n = 0 then 0 else -(B.cols t u))

theorem boundary_eval (i : Ω ≤ Ξ) (a : Vec A L.slots Ω) (b : Vec A B.slots Ω) :
    (B.boundaryForm L).compute i (pair a b) = L.out i a - incoming (B.out i b) := by
  funext t
  erw [compute,lin,Fintype.sum_sum_type,Pi.sub_apply,sub_eq_add_neg]
  apply congrArg₂ (· + ·)
  · change (∑ j, ρ A.R le_rfl (a ⟨t,j⟩) • rst M (mono i le_rfl t) (L.g t j)) = _
    simp only [ρ_id]
    rfl
  · change (∑ u : B.terms t, B.input b t u •
      rst M (mono i le_rfl t) (if n = 0 then 0 else -(B.cols t u))) = _
    by_cases h : n = 0
    · simp [incoming,h]
    simp only [incoming,h,ite_false,map_neg,smul_neg,Finset.sum_neg_distrib]
    exact congrArg Neg.neg (B.formula i b t)
end Basis

end Oka.Grauert.Blocks
