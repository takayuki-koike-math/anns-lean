module

public import Oka.ShortLinear

/-! The inverse limit as the subspace of compatible sequences, and an isomorphism test by componentwise unique lifting. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Tower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F : ℕ → Type}
variable [∀ n, AddCommGroup (E n)] [∀ n, AddCommGroup (F n)]
variable [∀ n, Module ℂ (E n)] [∀ n, Module ℂ (F n)]


abbrev Transitions (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)] :=
  ∀ k n : ℕ, E (k+n) →ₗ[ℂ] E n

def limit (t : Transitions E) : Submodule ℂ (∀ n, E n) where
  carrier := {x | ∀ k n : ℕ, t k n (x (k+n)) = x n}
  zero_mem' := fun k n => map_zero _
  add_mem' := by
    intro x y hx hy k n
    rw [Pi.add_apply,map_add,hx k n,hy k n]
    rfl
  smul_mem' := by
    intro a x hx k n
    rw [Pi.smul_apply,map_smul,hx k n]
    rfl

variable {t : Transitions E} {s : Transitions F}
variable (φ : ∀ n, E n →ₗ[ℂ] F n)
variable (e : ∀ k n x, s k n (φ (k+n) x) = φ n (t k n x))

def map : limit t →ₗ[ℂ] limit s where
  toFun x := ⟨fun n => φ n (x.val n),fun k n =>
    (e k n _).trans (congrArg (φ n) (x.property k n))⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (φ n) (x.val n) (y.val n))
  map_smul' a x := Subtype.ext (funext fun n => map_smul (φ n) a (x.val n))

theorem bijective (i : ∀ n, Function.Injective (φ n))
    (h : ∀ (y : limit s) n, ∃ x, φ n x = y.val n) :
    Function.Bijective (map φ e) := by
  constructor
  · intro x x' he
    exact Subtype.ext (funext fun n => i n (congrArg (fun z : limit s => z.val n) he))
  · intro y
    choose x hx using h y
    have g : x ∈ limit t := by
      intro k n
      apply i n
      rw [← e,hx,hx,y.property k n]
    exact ⟨⟨x,g⟩,Subtype.ext (funext hx)⟩

def equiv (i : ∀ n, Function.Injective (φ n))
    (h : ∀ (y : limit s) n, ∃ x, φ n x = y.val n) :
    limit t ≃ₗ[ℂ] limit s :=
  LinearEquiv.ofBijective (map φ e) (bijective φ e i h)

end Oka.Grauert.Tower
