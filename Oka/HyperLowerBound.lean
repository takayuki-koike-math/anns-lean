module

public import Oka.HyperSingle

/-! An additive functor derived on the right preserves every cohomological lower bound. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]

theorem below (M : DerivedCategory.Plus C) (a : ℤ) [M.IsGE a] (n : ℤ) (e : n < a) :
    IsZero ((derivedH F n).obj M) := by
  obtain ⟨K,h,⟨u⟩⟩ := M.exists_injective_nonempty_iso a
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj K
  let N : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj L.obj
  have : L.obj.IsStrictlyGE a := by
    exact (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff K.obj
      (InjectiveObject.ι C) a).mpr h
  have : N.IsStrictlyGE a := by unfold N; infer_instance
  exact (N.exactAt_of_isGE a n e).isZero_homology.of_iso
    (compute F M L (fun i => inferInstanceAs (Injective ((InjectiveObject.ι C).obj (K.obj.X i))))
      u.symm n)

theorem lower_bound (M : DerivedCategory.Plus C) (a : ℤ) [M.IsGE a] :
    (F.rightDerivedFunctorPlus.obj M).IsGE a :=
  (DerivedCategory.Plus.isGE_ι_obj_iff _ _).mp ((DerivedCategory.isGE_iff _ _).mpr
    (fun n e => below F M a n e))

theorem single_negative (X : C) (n : ℤ) (e : n < 0) :
    IsZero ((derivedH F n).obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) :=
  below F _ 0 n e
end Oka.Grauert.Hyper
