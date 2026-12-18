module

public import Oka.RelativeFlatnessOrder

/-! Local analytic equations for the relative flatness conditions on a Stein neighbourhood with regular closed fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt

def failure (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (k : ℕ) := {x | ¬orderAt f M k x}

def nonflat (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :=
  {x | ¬FlatOver f.lift M X.scalars x}

theorem failure_zero (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) :
    failure f M 0 = nonflat f M :=
  Set.ext fun x => not_congr (order_zero f M x)

theorem failure_equations (H : IsStein X.A) (m : Coherent X.R M)
    (a : ∀ᶠ y in 𝓝 x, RegularAt f n y) (h : k ≤ n) :
    EquationsAt X.A (failure f M k) x := by
  generalize e : n-k = d
  induction d generalizing k M with
  | zero =>
    have l : k = n := by omega
    subst k
    apply (analytic_iff_equations.mp (nonfree_analytic m) x).congr
    filter_upwards [a] with y b
    change y ∈ nonfree M ↔ ¬orderAt f M n y
    rw [order_last m b,not_not]
  | succ d ih =>
    obtain ⟨I,i,s,u⟩ := cover H m x
    have t := ih (k := k+1) (relations_coherent m s) (by omega) (by omega)
    have z := analytic_iff_equations.mp (onSet_analytic f (nonfree_analytic m) (n-k)) x
    apply (t.union z).congr
    filter_upwards [a,u] with y b v
    rw [Set.mem_union]
    change (¬orderAt f (relationsOf s) (k+1) y) ∨ _ ↔ ¬orderAt f M k y
    rw [order_step m H b h s v]
    tauto

theorem nonflat_equations (H : IsStein X.A) (m : Coherent X.R M)
    (a : ∀ᶠ y in 𝓝 x, RegularAt f n y) :
    EquationsAt X.A (nonflat f M) x := by
  rw [← failure_zero]
  exact failure_equations H m a (Nat.zero_le _)
end Oka.Grauert.AnalyticSpace.RelativeFlatness
