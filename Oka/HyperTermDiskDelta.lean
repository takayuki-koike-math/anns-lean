module

public import Oka.HyperTermDiskExact

/-! The connecting map for the identity disk is invertible after any bounded-below right derived functor. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 155000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {i j n m : ℤ} (W : Adjacent i j) (e : n+1 = m)

open DerivedCategory

omit [EnoughInjectives C] in
theorem acyclic_zero (K : CochainComplex.Plus C) (h : K.obj.Acyclic) :
    IsZero (Plus.Q.obj K) := by
  have z (t : ℤ) : IsZero ((homologyFunctor C t).obj (Plus.ι.obj (Plus.Q.obj K))) :=
    (h t).isZero_homology.of_iso ((homologyFunctorFactors C t).app K.obj)
  have : (Plus.Q.obj K).IsLE 0 :=
    (Plus.isLE_ι_obj_iff _ _).mp ((isLE_iff _ _).mpr fun i _ => z i)
  have : (Plus.Q.obj K).IsGE 1 :=
    (Plus.isGE_ι_obj_iff _ _).mp ((isGE_iff _ _).mpr fun i _ => z i)
  exact Plus.TStructure.t.isZero _ 0 1

omit [EnoughInjectives C] in
theorem disk_zero (X : C) :
    IsZero (piece (disk W.succ X) W.a W.c) :=
  acyclic_zero _ (disk_acyclic W X)

omit [HasDerivedCategory.{w'} D] in
theorem boundary_invertible (A : Abelian.SpectralObject D EInt)
    {a b c : EInt} (v : a ⟶ b) (w : b ⟶ c)
    (h : ∀ t, IsZero ((A.H t).obj (mk₁ (v ≫ w)))) :
    IsIso (A.δ v w n m e) := by
  have : Mono (A.δ v w n m e) :=
    (A.exact₃ v w _ rfl n m e).mono_g ((h n).eq_of_src _ _)
  have : Epi (A.δ v w n m e) :=
    (A.exact₁ v w _ rfl n m e).epi_f ((h m).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem disk_jump (X : C) : IsIso (jump F W e (disk W.succ X)) := by
  have u : IsIso ((spectral F (disk W.succ X)).δ (homOfLE W.left)
      (homOfLE W.right) n m e) :=
    boundary_invertible e _ _ _ fun t =>
      ((derivedH F t).map_isZero (disk_zero W X)).of_iso
        (spectralIso F _ (homOfLE W.left ≫ homOfLE W.right) t)
  unfold jump
  infer_instance
end Oka.Grauert.Hyper.Terms
