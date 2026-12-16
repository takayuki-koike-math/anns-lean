module

public import ANNS.ChapterII.GeometricDescentNative

/-! # ANNS II.3.103. The transition matrices of an arbitrary bundle are recovered on every common open. -/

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


namespace NativeCharts
variable {P : Regular B V} (c : NativeCharts P r)

theorem transition (i j : S) (h : T ≤ nativeOpen r V i) (k : T ≤ nativeOpen r V j) (x : T) :
    evaluate B x (c.frames.transition.g i j h k) =
      (native (r := r) (V := V)).transition i j x.val := by
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro l
  let y : Fin r → R (space B) T := Pi.single l 1
  have hy : atPoint B x ∘ y = Pi.single l 1 := by
    funext p
    by_cases hp : p = l <;> simp [y,hp]
  let a := ((c.frames.e j).coord k).symm y
  have hv : atPoint B x ∘ (c.frames.e j).coord k a = Pi.single l 1 := by
    rw [show (c.frames.e j).coord k a = y from LinearEquiv.apply_symm_apply _ _,hy]
  rw [← hv]
  refine Eq.trans ?_ (c.coordinate_transition i j h k a x).symm
  exact (funext (fun p ↦ (atPoint B x).map_mulVec (c.frames.transition.g i j h k).val
    ((c.frames.e j).coord k a) p)).symm.trans
    (congrArg (fun v ↦ atPoint B x ∘ v) (c.frames.transition_coord i j h k a))

theorem on_overlap (i j x : S) (hi : x ∈ nativeOpen r V i) (hj : x ∈ nativeOpen r V j) :
    (cocycle c.frames.transition).transition i j x =
      (native (r := r) (V := V)).transition i j x := by
  let y : ↥(nativeOpen r V i ⊓ nativeOpen r V j) := ⟨x,hi,hj⟩
  exact (evaluate_g c.frames.transition i j inf_le_left inf_le_right y).symm.trans
    (c.transition i j inf_le_left inf_le_right y)

include c in
theorem actual_regular (hB : Local B) : IsRegular (native (r := r) (V := V)) B := by
  intro i j
  apply (hB.regular_iff _).mpr
  apply hB.entries_of_section (c.frames.transition.matrix i j)
  intro x
  exact (c.on_overlap i j x.val x.property.1 x.property.2).symm.trans
    (evaluateOn_mem _ x.property)

def identityChange :
    CousinData.Change (cocycle c.frames.transition) (native (r := r) (V := V)) S where
  W i := nativeOpen r V i
  opened i := (nativeOpen r V i).isOpen
  cover x := ⟨x,mem_baseSet_trivializationAt _ _ x⟩
  l := id
  r := id
  left _ := Set.Subset.rfl
  right _ := Set.Subset.rfl
  ψ _ _ := 1
  cont _ := continuousOn_const

theorem related (hB : Local B) :
    Related B (cocycle c.frames.transition) (native (r := r) (V := V)) := by
  refine ⟨c.identityChange,?_,?_⟩
  · intro i j x hi hj
    change 1 * (cocycle c.frames.transition).transition i j x * (1 : ComplexGL r)⁻¹ = _
    rw [one_mul,inv_one,mul_one,c.on_overlap i j x hi hj]
    rfl
  · intro i
    apply (hB.regular_iff _).mpr
    apply hB.entries_of_section 1
    exact fun x ↦ (map_one (evaluate B x)).symm

end NativeCharts

end ANNS.ChapterII.Ringed.GeometricDescent
