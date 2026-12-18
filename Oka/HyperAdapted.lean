module

public import Oka.HyperCycleMap

/-! Resolving bounded-below complexes by a class closed under cokernels of monomorphisms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated CochainComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable {P : C → Prop}

structure Adapted (P : C → Prop) : Prop where
  of_iso : ∀ {A B : C}, (A ≅ B) → P B → P A
  inj : ∀ {A : C}, Injective A → P A
  sum : ∀ {A B : C}, P A → Injective B → P (A ⊞ B)
  quot : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃

variable (a : Adapted P)
include a

theorem Adapted.cycles (K : CochainComplex C ℤ) (n : ℤ) (w : K.IsStrictlyGE n)
    (t : ∀ i, P (K.X i)) (e : K.Acyclic) (i : ℤ) : P (cycleObj K i) := by
  have h (r : ℕ) (j : ℤ) (b : j < n + r) : P (cycleObj K j) := by
    induction r generalizing j with
    | zero =>
      exact a.inj (IsZero.of_mono (enter K j) (K.isZero_of_isStrictlyGE n j (by omega))).injective
    | succ r ih =>
      obtain ⟨k,rfl⟩ : ∃ k : ℤ, j = k+1 := ⟨j-1,by omega⟩
      exact a.quot (step_exact K e k) (ih k (by omega)) (t k)
  exact h (i+1-n).toNat i (by omega)

theorem Adapted.computes
    (h : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → (S.map F).ShortExact) :
    Computes F P where
  of_iso := a.of_iso
  sum := a.sum
  exact K n w t e := map_of_step F K
    (fun i => h _ (step_exact K e i) (a.cycles K n w t e i))
end Oka.Grauert.Hyper
