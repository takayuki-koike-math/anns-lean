module

public import ANNS.ChapterII.GeometricDescentRegularClasses

/-! # ANNS II.3.103. Read the transition matrices of a section sheaf in the actual bundle trivializations. -/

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

open CousinData.Vector (Model nativeAtlas unit_apply)
open scoped CousinData.Vector Bundle
open FiberBundle
variable {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace (Model r) V)]
    [FiberBundle (Model r) V] [VectorBundle ℂ (Model r) V]

abbrev nativeOpen (r : ℕ) (V : S → Type) [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace (Model r) V)] [FiberBundle (Model r) V] (i : S) : Opens S :=
  ⟨(trivializationAt (Model r) V i).baseSet,(trivializationAt (Model r) V i).open_baseSet⟩

structure NativeCharts (P : Regular B V) (r : ℕ) [TopologicalSpace (TotalSpace (Model r) V)]
    [FiberBundle (Model r) V] [VectorBundle ℂ (Model r) V] where
  chart : ∀ x, BasisChart P (nativeOpen r V x) (Fin r)
  coord : ∀ i x (v : V x),
    (chart i).read x v = (trivializationAt (Model r) V i).continuousLinearMapAt ℂ x v

namespace NativeCharts
variable {P : Regular B V} (c : NativeCharts P r)

def frames : Frames P.sheaf r where
  I := S
  U := nativeOpen r V
  cover := top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,mem_baseSet_trivializationAt _ _ x⟩)
  e i := Triv.reindex (c.chart i).chart (Equiv.refl _)

theorem coord_value (i : S) (h : T ≤ nativeOpen r V i) (a : sec P.sheaf T) (x : T) :
    atPoint B x ∘ ((c.frames.e i).coord h a) =
      (trivializationAt (Model r) V i).continuousLinearMapAt ℂ x.val (P.ev a x) :=
  c.coord _ _ _

def native : CousinData.Cocycle S S (ComplexGL r) := (nativeAtlas r V).cocycle

theorem coordinate_transition (i j : S) (h : T ≤ nativeOpen r V i) (k : T ≤ nativeOpen r V j)
    (a : sec P.sheaf T) (x : T) :
    ((native (r := r) (V := V)).transition i j x.val).val *ᵥ
        (atPoint B x ∘ (c.frames.e j).coord k a) =
      atPoint B x ∘ (c.frames.e i).coord h a := by
  rw [c.coord_value j k,c.coord_value i h]
  let e := trivializationAt (Model r) V i
  let f := trivializationAt (Model r) V j
  have hi : x.val ∈ e.baseSet := h x.property
  have hj : x.val ∈ f.baseSet := k x.property
  change CousinData.Vector.unitOfEquiv (f.coordChangeL ℂ e x.val) •
    (f.continuousLinearMapAt ℂ x.val (P.ev a x)) = e.continuousLinearMapAt ℂ x.val (P.ev a x)
  rw [unit_apply,Trivialization.coordChangeL_apply (R := ℂ) f e ⟨hj,hi⟩,
    ← f.symmL_apply (R := ℂ) hj,f.symmL_continuousLinearMapAt hj,e.continuousLinearMapAt_apply_of_mem ℂ hi]

end NativeCharts

end ANNS.ChapterII.Ringed.GeometricDescent
