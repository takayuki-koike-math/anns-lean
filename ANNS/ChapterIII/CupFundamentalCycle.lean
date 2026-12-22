module

public import ANNS.ChapterIII.CupEvaluation

/-! # ANNS III.2, (202)–(203). A signed simplicial cycle from paired oriented faces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Function
open scoped Simplicial BigOperators Classical
namespace ANNS.ChapterIII.IntersectionCup

open ANNS.Integral.SimplicialCochains

variable {n m p q r : ℕ}

universe u v
variable {X Y : SSet.{u}} {F : Type v} [Ring F]

open ANNS.Integral.NonnegativeCohomology (cycles boundary boundaries classOf)


variable {T : Type*} [Fintype T]

def generator (s : X _⦋n⦌) : Chain X n :=
  (X.ιChainComplex (R:=ModuleCat.of ℤ (ULift.{u} ℤ)) s).hom (ULift.up 1)

def chain (σ : T → X _⦋n⦌) (o : T → ℤ) : Chain X n :=
  ∑ i : T,o i • generator (σ i)

theorem valueAt_chain (σ : T → X _⦋n⦌) (o : T → ℤ) (w : Cochain X F n) :
    valueAt F (chain σ o) w = ∑ i : T,o i • w (σ i) := by
  change (functionEquiv X F n).symm w (∑ i : T,o i • generator (σ i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (o i • ·) (functionEquiv_symm_generator X F n w (σ i))

def side (σ : T → X _⦋n+1⦌) (p : T × Fin (n+2)) : X _⦋n⦌ :=
  X.δ p.2 (σ p.1)

def sign (o : T → ℤ) (p : T × Fin (n+2)) : ℤ := o p.1 * (-1)^p.2.val

private theorem distribute {A : Type*} [AddCommGroup A] {J : Type*} [Fintype J]
    (a : ℤ) (b : J → ℤ) (x : J → A) :
    a • (∑ j,b j • x j) = ∑ j,(a*b j) • x j := by
  simp only [Finset.smul_sum,smul_smul]

private theorem cancel_side {A : Type*} [AddCommGroup A] (a : ℤ) (x : A) :
    a • x + (-a) • x = 0 := by rw [neg_smul,add_neg_cancel]

theorem faces_chain (σ : T → X _⦋n+1⦌) (o : T → ℤ) :
    ((integerComplex X).d (n+1) n).hom (chain σ o) =
      ∑ p : T × Fin (n+2),sign o p • generator (side σ p) := by
  rw [Fintype.sum_prod_type]
  rw [chain,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,generator,chain_boundary_generator]
  exact distribute (o i) (fun j : Fin (n+2) => (-1)^j.val) (fun j => generator (X.δ j (σ i)))

/-- Each codimension-one face is paired with the same parametrized face
of the opposite induced orientation. -/
structure Paired (σ : T → X _⦋n+1⦌) (o : T → ℤ) where
  mate : T × Fin (n+2) → T × Fin (n+2)
  twice : Involutive mate
  same : ∀ p,side σ (mate p) = side σ p
  opposite : ∀ p,sign o (mate p) = - sign o p
  unit : ∀ i,o i = 1 ∨ o i = -1

theorem Paired.closed {σ : T → X _⦋n+1⦌} {o : T → ℤ} (P : Paired σ o) :
    NoBoundary (chain σ o) := by
  intro m e
  obtain rfl := Nat.succ.inj e
  rw [faces_chain]
  apply Finset.sum_involution (fun p _ => P.mate p)
  · intro p _
    rw [P.opposite,P.same]
    exact cancel_side _ _
  · intro p _ h he
    have k := P.opposite p
    rw [he] at k
    have z : sign o p = 0 := by omega
    exact h (by rw [z, zero_smul])
  · exact fun _ _ => Finset.mem_univ _
  · exact fun p _ => P.twice p

end ANNS.ChapterIII.IntersectionCup
