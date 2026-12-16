module

public import ANNS.ChapterII.GeometricDescentValues
public import ANNS.ChapterII.RankDescentDual
public import ANNS.ChapterII.BundleSheafBasis

/-! # ANNS II.3.103. Dot-product frames for a geometric dual and the induced local isomorphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open InternalHom (dual eval)
variable {V W : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {P : Regular B V} {Q : Regular B W} {pair : ∀ x, W x → V x → ℂ}

structure Paired (P : Regular B V) (Q : Regular B W) (pair : ∀ x, W x → V x → ℂ)
    (U : Opens S) (r : ℕ) where
  e : BasisChart P U (Fin r)
  f : BasisChart Q U (Fin r)
  eval_eq : ∀ x ∈ U, ∀ (a : W x) (v : V x), f.read x a ⬝ᵥ e.read x v = pair x a v

namespace Paired
variable (p : Paired P Q pair U r)

def source : Triv P.sheaf U r := Triv.reindex p.e.chart (Equiv.refl _)
def target : Triv Q.sheaf U r := Triv.reindex p.f.chart (Equiv.refl _)

def pairing (h : T ≤ U) : sec Q.sheaf T ≃ₗ[R (space B) T] sec (dual P.sheaf) T :=
  (p.target.coord h).trans (p.source.dual.coord h).symm

theorem pairing_coord (h : T ≤ U) (a : sec Q.sheaf T) :
    p.source.dual.coord h (p.pairing h a) = p.target.coord h a :=
  LinearEquiv.apply_symm_apply _ _

theorem res_pairing (h : T ≤ U) (k : D ≤ T) (a : sec Q.sheaf T) :
    resM k (p.pairing h a) = p.pairing (k.trans h) (resM k a) := by
  apply (p.source.dual.coord (k.trans h)).injective
  rw [← p.source.dual.coords_res h k,p.pairing_coord,p.pairing_coord,p.target.coords_res h k]

theorem pairing_apply (h : T ≤ U) (a : sec Q.sheaf T) (v : sec P.sheaf T) (x : T) :
    atPoint B x (eval (p.pairing h a) le_rfl v) = pair x.val (Q.ev a x) (P.ev v x) := by
  rw [p.source.evaluation h,p.pairing_coord,← p.eval_eq x.val (h x.property)]
  simp only [dotProduct,map_sum,map_mul]
  rfl

theorem pairing_subopen (h : T ≤ U) (a : sec Q.sheaf T) (k : D ≤ T) (v : sec P.sheaf D) (x : D) :
    atPoint B x (eval (p.pairing h a) k v) =
      pair x.val (Q.ev a ⟨x.val,k x.property⟩) (P.ev v x) := by
  change atPoint B x (eval (resM k (p.pairing h a)) (le_refl D) v) = _
  rw [p.res_pairing,p.pairing_apply]
  rfl

theorem agree (q : Paired P Q pair D s) (h : T ≤ U) (k : T ≤ D) (a : sec Q.sheaf T) :
    p.pairing h a = q.pairing k a := by
  apply InternalHom.ext
  intro L l v
  apply Subtype.ext
  funext x
  exact (p.pairing_subopen h a l v x).trans (q.pairing_subopen k a l v x).symm

end Paired

end ANNS.ChapterII.Ringed.GeometricDescent
