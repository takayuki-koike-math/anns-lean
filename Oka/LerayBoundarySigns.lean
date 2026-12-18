module

public import Oka.LerayBoundaryCycles

/-! Alternating signs and their cumulative effect on the normalization of a cohomological edge map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def sign : ℕ → A → A
  | 0, x => x
  | n+1, x => -sign n x

theorem sign_neg (n : ℕ) (x : A) : sign n (-x) = -sign n x := by
  induction n <;> simp_all [sign]

theorem sign_map (v : A →+ B) (n : ℕ) (x : A) :
    v (sign n x) = sign n (v x) := by
  induction n <;> simp_all [sign]

theorem sign_add (n : ℕ) (x y : A) :
    sign n (x + y) = sign n x + sign n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sign,ih,neg_add,sign,sign]

theorem sign_sq (n : ℕ) (x : A) : sign n (sign n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sign,sign,sign_neg,neg_neg,ih]

def normalize : ℕ → A →+ A
  | 0 => AddMonoidHom.id _
  | n+1 => (normalize n).comp {
      toFun := sign (n+1)
      map_zero' := (sign_map (0 : A →+ A) (n+1) 0).symm
      map_add' := sign_add _ }

theorem normalize_map (v : A →+ B) (n : ℕ) (x : A) :
    v (normalize n x) = normalize n (v x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change v (normalize n (sign (n+1) x)) = normalize n (sign (n+1) (v x))
    rw [ih,sign_map]

theorem normalize_sq (n : ℕ) (x : A) : normalize n (normalize n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change normalize n (sign (n+1) (normalize n (sign (n+1) x))) = x
    rw [← sign_map,sign_sq,ih]
end Oka.Grauert.LerayBoundary
