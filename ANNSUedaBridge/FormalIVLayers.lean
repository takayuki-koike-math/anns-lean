module

public import ANNSUedaBridge.FormalIVFiltration
public import Mathlib.RingTheory.Ideal.Maps

/-! # ANNS IV.2.14. The ring of compatible sections and its evaluations -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

/-- Lift a prescribed value to a compatible family.  The argument applies
both to sections of the ring and to sections of its finite modules. -/
theorem lift_section {A : ℕ → Type*} (f : ∀ {i j : ℕ}, i ≤ j → A j → A i)
    (one : ∀ i x, f (le_refl i) x = x)
    (comp : ∀ {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) x, f h (f g x) = f (h.trans g) x)
    (onto : ∀ i, Surjective (f (Nat.le_succ i))) (m : ℕ) (x : A m) :
    ∃ a : ∀ i, A i, (∀ {i j} (h : i ≤ j), f h (a j) = a i) ∧ a m = x := by
  choose up hup using fun i (y : A i) => onto i y
  let a : ∀ i, A i := Nat.rec (motive := A) (f (Nat.zero_le m) x)
    (fun i z => if h : i+1 ≤ m then f h x else up i z)
  have low {i : ℕ} (hi : i ≤ m) : a i = f hi x := by
    cases i with
    | zero => rfl
    | succ i => exact dite_eq_left hi
  have step (i : ℕ) : f (Nat.le_succ i) (a (i+1)) = a i := by
    by_cases hi : i+1 ≤ m
    · rw [low hi,low ((Nat.le_succ i).trans hi),comp]
    · have he : a (i+1) = up i (a i) := dite_eq_right hi
      rw [he,hup]
  refine ⟨a,?_,(low (le_refl m)).trans (one m x)⟩
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact one _ _
  | succ k h ih =>
      exact (comp h (Nat.le_succ k) _).symm.trans ((congrArg (f h) (step k)).trans ih)

/-- The sections on the finite neighbourhoods.  Zero denotes the reduced
stage and an index m denotes order m+1. -/
structure Layers (A : ℕ → Type*) [∀ n, CommRing (A n)] where
  res : ∀ {i j : ℕ}, i ≤ j → A j →+* A i
  one : ∀ i x, res (le_refl i) x = x
  comp : ∀ {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) x, res h (res g x) = res (h.trans g) x
  onto : ∀ i, Surjective (res (Nat.le_succ i))
  ker : ∀ {i j : ℕ} (h : i ≤ j),
    RingHom.ker (res h) = RingHom.ker (res (Nat.zero_le j)) ^ (i+1)

namespace Layers
variable {A : ℕ → Type*} [∀ n, CommRing (A n)] (D : Layers A)

def b (n : ℕ) : Ideal (A n) := RingHom.ker (D.res (Nat.zero_le n))

theorem nil (n : ℕ) : D.b n ^ (n+1) = ⊥ := by
  rw [b, ← D.ker (le_refl n)]
  apply eq_bot_iff.mpr
  intro x hx
  change D.res (le_refl n) x = 0 at hx
  exact (D.one n x).symm.trans hx

def ring : Subring (∀ n, A n) where
  carrier := {a | ∀ {i j} (h : i ≤ j), D.res h (a j) = a i}
  zero_mem' := fun {_ _} h => map_zero (D.res h)
  one_mem' := fun {_ _} h => map_one (D.res h)
  add_mem' := by
    intro a b ha hb i j h
    exact (map_add (D.res h) (a j) (b j)).trans (congrArg₂ (· + ·) (ha h) (hb h))
  neg_mem' := by
    intro a ha i j h
    exact (map_neg (D.res h) (a j)).trans (congrArg Neg.neg (ha h))
  mul_mem' := by
    intro a b ha hb i j h
    exact (map_mul (D.res h) (a j) (b j)).trans (congrArg₂ (· * ·) (ha h) (hb h))

/-- The compatible sections on a compact set. -/
abbrev B := ↥D.ring

def ev (n : ℕ) : D.B →+* A n where
  toFun a := a.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[ext]
theorem ext {x y : D.B} (h : ∀ n, D.ev n x = D.ev n y) : x = y :=
  Subtype.ext (funext h)

theorem compat {i j : ℕ} (h : i ≤ j) (x : D.B) : D.res h (D.ev j x) = D.ev i x :=
  x.property h

theorem ev_surjective (n : ℕ) : Surjective (D.ev n) := by
  intro x
  obtain ⟨a,h,e⟩ := lift_section (A := A) (fun {_ _} l => D.res l) D.one
    (fun l k y => D.comp l k y) D.onto n x
  exact ⟨⟨a,h⟩,e⟩

theorem res_surjective {i j : ℕ} (h : i ≤ j) : Surjective (D.res h) := by
  intro y
  obtain ⟨x,rfl⟩ := D.ev_surjective i y
  exact ⟨D.ev j x,D.compat h x⟩

end Layers

end ANNS.ChapterIV.SteinLimit
