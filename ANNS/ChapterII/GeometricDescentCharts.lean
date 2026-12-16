module

public import ANNS.ChapterII.GeometricDescentCore

/-! # ANNS II.3.103. Formula for the sections of the bundle in its actual native charts. -/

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

open CousinData.Vector (Model asOperator vectorCore)
variable (A : Cocycle (space B) r)

def read (i : A.I) (x : S) : Fiber A x →L[ℂ] Model r :=
  ((core A).localTriv i).continuousLinearMapAt ℂ x

theorem read_change (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) (x : T)
    (v : Fiber A x.val) :
    (evaluate B x (A.g i j h k)).val *ᵥ (read A j x.val v) = read A i x.val v := by
  let e := (core A).localTriv i
  let f := (core A).localTriv j
  have hi : x.val ∈ e.baseSet := h x.property
  have hj : x.val ∈ f.baseSet := k x.property
  rw [evaluate_g,← change A i j x.val hi hj]
  change f.coordChangeL ℂ e x.val (f.continuousLinearMapAt ℂ x.val v) =
    e.continuousLinearMapAt ℂ x.val v
  rw [Trivialization.coordChangeL_apply (R := ℂ) f e ⟨hj,hi⟩,← f.symmL_apply (R := ℂ) hj,
    f.symmL_continuousLinearMapAt hj,e.continuousLinearMapAt_apply_of_mem ℂ hi]

/-- The only regularity we need is that chart coordinates of sections and the
constant frame sections are regular on the chart. -/
structure Charts (P : Regular B (Fiber A)) where
  e : ∀ i, BasisChart P (A.U i) (Fin r)
  coord : ∀ i (x : S) (v : Fiber A x), (e i).read x v = read A i x v

variable {A} {P : Regular B (Fiber A)}

namespace Charts
variable (c : Charts A P)

def triv (i : A.I) : Triv P.sheaf (A.U i) r :=
  Triv.reindex (c.e i).chart (Equiv.refl _)

def frames : Frames P.sheaf r := ⟨A.I,A.U,A.cover,c.triv⟩

theorem coord_value (i : A.I) (h : T ≤ A.U i) (a : sec P.sheaf T) (x : T) :
    atPoint B x ∘ ((c.triv i).coord h a) = read A i x.val (P.ev a x) :=
  c.coord i _ _

theorem coord_change (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) (a : sec P.sheaf T) :
    act (A.g i j h k) ((c.triv j).coord k a) = (c.triv i).coord h a := by
  funext l
  apply Subtype.ext
  funext x
  have he := read_change A i j h k x (P.ev a x)
  rw [← c.coord_value j k,← c.coord_value i h] at he
  exact ((atPoint B x).map_mulVec (A.g i j h k).val ((c.triv j).coord k a) l).trans
    (congrFun he l)

end Charts

end ANNS.ChapterII.Ringed.GeometricDescent
