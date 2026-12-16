module

public import ANNS.ChapterII.PointFiberEvaluation
public import ANNS.ChapterII.PointFiberExact

/-! # ANNS II.3.98, II.3.107, II.3.110. The obstruction to exactness at a complex point and its holomorphic example. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates PullbackStalk
open Origin (C onePoint)
open scoped TensorProduct
variable {S : LocRingSpC} (f : C.object ⟶ S)


local instance : Subsingleton C.object.space.toRingedSpace := inferInstanceAs (Subsingleton Unit)

open ANNS.HolomorphicGerm Functions Origin

theorem exact_iff_maximal :
    ExactFunctor (inverse (objRing f)) ↔ maximal f = ⊥ := by
  rw [← kernel,← RingHom.injective_iff_ker_eq_bot]
  refine ⟨fun he ↦ injective_of_exact f.val he (),fun hinj ↦ ?_⟩
  apply (PullbackStalk.exact_iff (objRing f)).mpr
  intro x
  have h : x = () := Subsingleton.elim _ _
  subst x
  exact RingHom.Flat.of_bijective (f := PullbackStalk.sharp (objRing f) ()) ⟨hinj,surj f⟩

theorem not_exact_of_nonunit (a : S.space.presheaf.stalk (center f))
    (hn : a ≠ 0) (hu : ¬IsUnit a) : ¬ExactFunctor (inverse (objRing f)) := by
  intro he
  have h : a ∈ maximal f := hu
  rw [(exact_iff_maximal f).mp he] at h
  exact hn h

variable {Ω : Opens ℂ} (x : Ω)

theorem not_exact : ¬ExactFunctor (inverse (Origin.ringMap x)) := by
  let a := (analyticEquiv x).symm (w x.val)
  have hn : a ≠ 0 :=
    (map_ne_zero_iff _ (analyticEquiv x).symm.injective).mpr (w_irreducible _).ne_zero
  apply not_exact_of_nonunit (Origin.pointMap x) a hn
  intro h
  exact w_not_unit x.val ((congrArg IsUnit ((analyticEquiv x).apply_symm_apply (w x.val))).mp
    (h.map (analyticEquiv x)))

theorem not_flat : ¬ Modules.Flat (asModule (Origin.ringMap x)) :=
  fun h ↦ not_exact x ((proposition_3_107_iff _).mpr h)

/-- A complex point pulls modules back exactly if and only if the ambient stalk is a field. -/
theorem exact_iff_field :
    ExactFunctor (inverse (objRing f)) ↔ IsField (S.space.presheaf.stalk (center f)) :=
  (exact_iff_maximal f).trans IsLocalRing.isField_iff_maximalIdeal_eq.symm

end ANNS.ChapterII.Ringed.PointFiber
