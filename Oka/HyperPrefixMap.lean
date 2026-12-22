module

public import Oka.HyperPrefixEdge

/-! The upper tail bound also works after termwise application of any additive functor, irrespective of exactness. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' v'' u'' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
open Hyper.Terms

variable {B : Type u''} [Category.{v''} B] [Abelian B]
variable (J : B ⥤ C) [J.Additive]
variable (K : CochainComplex.Plus B) (m n : ℤ) (e : n < m)
attribute [local instance] complex_additive

omit [HasDerivedCategory C] [EnoughInjectives C] in
theorem mapped_beyond :
    (J.mapCochainComplexPlus.obj (beyond K m)).obj.IsStrictlyGE (m+1) := by
  have := beyond_ge K m
  change CochainComplex.IsStrictlyGE
    ((J.mapHomologicalComplex (.up ℤ)).obj (beyond K m).obj) (m+1)
  infer_instance

include e in
theorem mapped_prefix_edge :
    IsIso ((derivedH F n).map (Plus.Q.map (J.mapCochainComplexPlus.map (upperCut K m).g))) :=
  right_strict F _ (((upper_split K m).map J).exact) m n e (mapped_beyond J K m)
end Oka.Grauert.Hyper.Exchange
