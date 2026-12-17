module

public import ANNS.ChapterIII.HomBundleSections

/-! # ANNS III.2.13. The change-of-frame rule on Hom sections and compatibility with composition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

namespace HomBundle

theorem good_iff {i : P.I} {j : Q.I} (hi : x ∈ P.U i) (hj : x ∈ Q.U j) :
    (bundle P Q).data.Good b x ↔ A.Good (P.operator Q b i j) x := by
  have he := (coordinates P Q).good_iff (f := b) (i := (i,j)) (x := x) ⟨hi,hj⟩
  change (bundle P Q).data.Good b x ↔
    A.Good (fun z ↦ pack r s (P.operator Q b i j z)) x at he
  refine he.trans ⟨fun h ↦ ?_,fun h ↦ h.postcomp ((pack r s).analyticAt _)⟩
  exact (h.postcomp ((pack r s).symm.analyticAt _)).congr
    (Eventually.of_forall fun y ↦ (pack r s).symm_apply_apply _)

theorem map_iff :
    P.IsMap Q b ↔ ∀ x, (bundle P Q).data.Good b x := by
  constructor
  · intro hb x
    obtain ⟨i,hi⟩ := P.cover x
    obtain ⟨j,hj⟩ := Q.cover x
    exact (good_iff P Q (i := i) (j := j) hi hj).mpr
      (P.operator_good Q (P.compatible Q hb) (i := i) (j := j) hi hj)
  · intro hb
    apply P.of_operators Q
    intro x
    obtain ⟨i,hi⟩ := P.cover x
    obtain ⟨j,hj⟩ := Q.cover x
    exact ⟨i,j,hi,hj,(good_iff P Q (i := i) (j := j) hi hj).mp (hb x)⟩

variable {U : Opens X} {Y' : X → Type} [∀ x, AddCommGroup (Y' x)]
    [∀ x, Module ℂ (Y' x)] [TopologicalSpace (TotalSpace (H t) Y')]
    (R : Presentation A Y' t)

theorem over_comp (u : P.sheaf.over U ⟶ Q.sheaf.over U)
    (w : Q.sheaf.over U ⟶ R.sheaf.over U) (y : U) :
    value P R (overEquiv P R U (u ≫ w)) y =
      (value Q R (overEquiv Q R U w) y).comp (value P Q (overEquiv P Q U u) y) := by
  apply LinearMap.ext
  intro v
  obtain ⟨i,hi⟩ := P.cover y.val
  let T := U ⊓ P.U i
  let h : T ≤ U := inf_le_left
  let t := (P.basis i).constantSection (T := T) inf_le_right (P.read i y.val v)
  let z : T := ⟨y.val,y.property,hi⟩
  have hv : P.predicate.ev t z = v := P.write_read (i := i) hi v
  change value P R _ ⟨z.val,h z.property⟩ v =
    value Q R _ ⟨z.val,h z.property⟩ (value P Q _ ⟨z.val,h z.property⟩ v)
  rw [← hv,over_apply P Q u h,over_apply Q R w h,over_apply P R _ h]
  rfl

end HomBundle

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
