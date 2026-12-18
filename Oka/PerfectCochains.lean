module

public import Oka.PerfectRows

/-! Cochains indexed with the first cohomology group H⁰ at term 1. At term 0 we take the identity as the incoming map, so the extra term has zero cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RingTheory.Sequence
variable {R : Type} [CommRing R] {I J K L : Type}

structure Cochains (R : Type) [CommRing R] where
  X : ℕ → Type
  [ab : ∀ i, AddCommGroup (X i)]
  [modu : ∀ i, Module R (X i)]
  d : ∀ i, X i →ₗ[R] X (i+1)
  start : d 0 = 0
  sq : ∀ i x, d (i+1) (d i x) = 0

attribute [instance] Cochains.ab Cochains.modu

def Cochains.left (C : Cochains R) : ∀ j, C.X (j-1) →ₗ[R] C.X j
  | 0 => LinearMap.id
  | j+1 => C.d j

variable {C E : Cochains R} {j : ℕ}

theorem Cochains.zero (C : Cochains R) (j : ℕ) (x : C.X (j-1)) :
    C.d j (C.left j x) = 0 := by
  cases j with
  | zero => rw [C.start,LinearMap.zero_apply]
  | succ i => exact C.sq i x

structure Arrow (C E : Cochains R) where
  apply : ∀ j, C.X j →ₗ[R] E.X j
  comm : ∀ j x, apply (j+1) (C.d j x) = E.d j (apply j x)

theorem Arrow.prev (e : Arrow C E) (j : ℕ) (x : C.X (j-1)) :
    e.apply j (C.left j x) = E.left j (e.apply (j-1) x) := by
  cases j with
  | zero => rfl
  | succ i => exact e.comm i x

structure Block (C : Cochains R) (j : ℕ) (I J : Type) where
  finite : Finite I
  lift : (I → R) →ₗ[R] C.X j
  out : (I → R) →ₗ[R] (J → R)

def Block.push (F : Block C j I J) (e : Arrow C E) : Block E j I J where
  finite := F.finite
  lift := (e.apply j).comp F.lift
  out := F.out

def Block.blank (C : Cochains R) (j : ℕ) : Block C j Empty Empty where
  finite := inferInstance
  lift := 0
  out := 0

def Kills (P : Ideal R) (F : Block C j I J) : Prop :=
  ∀ x, Inside P x → F.lift x = 0

structure Step (P : Ideal R) (F : Block C j I J) (G : Block C (j+1) J K) : Prop where
  kills : Kills P F
  chain : ∀ x, C.d j (F.lift x) = G.lift (F.out x)
  square : ∀ x, G.out (F.out x) = 0
  solve : ∀ x a, C.d j x = G.lift a → Inside P (G.out a) →
    ∃ (c : I → R) (y : C.X (j-1)), x = C.left j y + F.lift c ∧ Inside P (a - F.out c)
end Oka.Grauert.Perfect
