module

public import Oka.HyperSpectralEnds

/-! A finite exhaustive filtration with short exact sequences and explicit stable-page bounds on each diagonal. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 102000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]

structure Convergence (E : E₂CohomologicalSpectralSequence D) (a n : ℤ) (A : D) where
  obj : ℤ → D
  emb : ∀ q, obj q ⟶ A
  mono : ∀ q, Mono (emb q)
  next : ∀ q, obj q ⟶ obj (q+1)
  fac : ∀ q, next q ≫ emb (q+1) = emb q
  zero : ∀ q, q ≤ a → IsZero (obj q)
  full : ∀ q, n < q → IsIso (emb q)
  gr : ℤ → D
  out : ∀ q, obj (q+1) ⟶ gr q
  comp : ∀ q, next q ≫ out q = 0
  exact : ∀ q, (ShortComplex.mk _ _ (comp q)).ShortExact
  stable : ∀ (r q : ℤ) (hr : 2 ≤ r) (_l : q-r+2 ≤ a) (_h : n-q < r), (E.page r hr).X (n-q,q) ≅ gr q

namespace Convergence
variable {E : E₂CohomologicalSpectralSequence D} {a n : ℤ} {A B : D}
variable (c : Convergence E a n A)

def changeTarget (e : A ≅ B) : Convergence E a n B where
  obj := c.obj
  emb q := c.emb q ≫ e.hom
  mono q := by let _ := c.mono q; infer_instance
  next := c.next
  fac q := by rw [← assoc,c.fac]
  zero := c.zero
  full q h := by let _ := c.full q h; infer_instance
  gr := c.gr
  out := c.out
  comp := c.comp
  exact := c.exact
  stable := c.stable

def diagonal (q : ℤ) (l : a ≤ q) (h : q ≤ n)
    (r : ℤ) (hr : n-a+2 ≤ r) :
    (E.page r (by omega)).X (n-q,q) ≅ c.gr q :=
  c.stable r q (by omega) (by omega) (by omega)

def terminal : c.obj (n+1) ≅ A :=
  let _ := c.full (n+1) (by omega)
  asIso (c.emb (n+1))
end Convergence
end Oka.Grauert.Hyper
