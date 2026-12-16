module

public import Oka.TowerThreshold
public import Oka.TowerComparison
public import Mathlib.RingTheory.AdicCompletion.Basic

/-! Identification of mathlib AdicCompletion with a tower of complex quotient spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Tower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] (I : Ideal R) (V : Type)
variable [AddCommGroup V] [Module ℂ V] [Module R V] [SMul ℂ R] [IsScalarTower ℂ R V]


abbrev powPiece (n : ℕ) := I^n • (⊤ : Submodule R V)

def adicDiagram : Diagram (fun n => V ⧸ powPiece I V n) where
  down h := (AdicCompletion.transitionMap I V h).restrictScalars ℂ
  comp _ _ x := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

def mathlibEquiv : AdicCompletion I V ≃ₗ[ℂ] limit (adicDiagram I V).arrows where
  toFun x := ⟨x.val,fun k n => x.property (Nat.le_add_left n k)⟩
  invFun y := ⟨y.val,fun {_ _} h => (adicDiagram I V).compatible y h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V} (J : ℕ → Submodule ℂ V)
variable (he : ∀ n, (powPiece I V n).restrictScalars ℂ = J n)

def reduceEquiv (n : ℕ) : (V ⧸ powPiece I V n) ≃ₗ[ℂ] V ⧸ J n :=
  Submodule.quotEquivOfEq _ _ (he n)

theorem reduceEquiv_mk (n : ℕ) (x : V) :
    reduceEquiv I J he n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  Submodule.quotEquivOfEq_mk _ _ (he n) x

variable (t : Transitions (fun n => V ⧸ J n))
variable (ht : ∀ (k n : ℕ) (x : V), t k n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x)

def identified : AdicCompletion I V ≃ₗ[ℂ] limit t :=
  (mathlibEquiv I V).trans (liftEquiv (reduceEquiv I J he) (by
    intro k n x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [reduceEquiv_mk,ht]
    exact (reduceEquiv_mk I J he n x).symm))

theorem identified_apply (x : AdicCompletion I V) (n : ℕ) :
    (identified I J he t ht x).val n = reduceEquiv I J he n (x.val n) := rfl

theorem identified_of (x : V) (n : ℕ) :
    (identified I J he t ht (AdicCompletion.of I V x)).val n = Submodule.Quotient.mk x :=
  reduceEquiv_mk I J he n x

end Oka.Grauert.Tower
