module

public import ANNS.ChapterII.GeometricDescentDualFrames
public import ANNS.ChapterII.RankDescentHomRank

/-! # ANNS II.3.103. Local identification of operator sections with sections of the sheaf Hom. -/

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

open InternalHom (homSheaf atOpen)
variable {V W L : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    {P : Regular B V} {Q : Regular B W} {Z : Regular B L} {actOn : ∀ x, L x → V x → W x}

def asMatrix {r s : ℕ} (a : Fin (r*s) → ℂ) : Matrix (Fin s) (Fin r) ℂ :=
  Matrix.of (fun j i ↦ a (finProdFinEquiv (i,j)))

structure OperatorFrame (P : Regular B V) (Q : Regular B W) (Z : Regular B L)
    (actOn : ∀ x, L x → V x → W x) (U : Opens S) (r s : ℕ) where
  e : BasisChart P U (Fin r)
  f : BasisChart Q U (Fin s)
  g : BasisChart Z U (Fin (r*s))
  coord : ∀ x ∈ U, ∀ (a : L x) (v : V x),
    asMatrix (g.read x a) *ᵥ e.read x v = f.read x (actOn x a v)

namespace OperatorFrame
variable (p : OperatorFrame P Q Z actOn U r s)

def source : Triv P.sheaf U r := Triv.reindex p.e.chart (Equiv.refl _)
def target : Triv Q.sheaf U s := Triv.reindex p.f.chart (Equiv.refl _)
def maps : Triv Z.sheaf U (r*s) := Triv.reindex p.g.chart (Equiv.refl _)

def matching (h : T ≤ U) :
    sec Z.sheaf T ≃ₗ[R (space B) T] sec (homSheaf P.sheaf Q.sheaf) T :=
  (p.maps.coord h).trans ((p.source.hom p.target).coord (le_inf h h)).symm

theorem matching_coord (h : T ≤ U) (a : sec Z.sheaf T) :
    (p.source.hom p.target).coord (le_inf h h) (p.matching h a) = p.maps.coord h a :=
  LinearEquiv.apply_symm_apply _ _

theorem matching_res (h : T ≤ U) (k : D ≤ T) (a : sec Z.sheaf T) :
    resM k (p.matching h a) = p.matching (k.trans h) (resM k a) := by
  apply ((p.source.hom p.target).coord (le_inf (k.trans h) (k.trans h))).injective
  rw [← (p.source.hom p.target).coords_res (le_inf h h) k,p.matching_coord,p.matching_coord,
    p.maps.coords_res h k]

theorem matrix_value (h : T ≤ U) (a : sec Z.sheaf T) (x : T) :
    (p.source.homMatrix p.target h h (p.matching h a)).map (atPoint B x) =
      asMatrix (p.g.read x.val (Z.ev a x)) := by
  rw [Triv.homMatrix,p.matching_coord]
  rfl

theorem matching_apply (h : T ≤ U) (a : sec Z.sheaf T) (v : sec P.sheaf T) (x : T) :
    Q.ev (atOpen (p.matching h a) le_rfl v) x = actOn x.val (Z.ev a x) (P.ev v x) := by
  apply (p.f.left x.val (h x.property)).injective
  rw [← p.coord x.val (h x.property),← p.matrix_value h a x]
  let M := p.source.homMatrix p.target h h (p.matching h a)
  have he := congrArg (fun t ↦ atPoint B x ∘ t)
    (p.source.homMatrix_apply p.target h h (p.matching h a) v)
  exact he.symm.trans (funext (fun i ↦ (atPoint B x).map_mulVec M (p.source.coord h v) i))

theorem matching_subopen (h : T ≤ U) (a : sec Z.sheaf T) (k : D ≤ T) (v : sec P.sheaf D) (x : D) :
    Q.ev (atOpen (p.matching h a) k v) x =
      actOn x.val (Z.ev a ⟨x.val,k x.property⟩) (P.ev v x) := by
  change Q.ev (atOpen (resM k (p.matching h a)) (le_refl D) v) x = _
  rw [p.matching_res,p.matching_apply]
  rfl

theorem agree {l m : ℕ} (q : OperatorFrame P Q Z actOn D l m)
    (h : T ≤ U) (k : T ≤ D) (a : sec Z.sheaf T) :
    p.matching h a = q.matching k a := by
  apply InternalHom.ext
  intro O i v
  apply Q.ext
  intro x
  exact (p.matching_subopen h a i v x).trans (q.matching_subopen k a i v x).symm

end OperatorFrame

end ANNS.ChapterII.Ringed.GeometricDescent
