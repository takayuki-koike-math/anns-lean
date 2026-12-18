module

public import Oka.HyperWindowPrefix
public import Oka.HyperEdge

/-! The upper tail of a complex cannot affect cohomology below the last retained degree, for any additive right derived functor. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory
open Hyper.Terms
variable (A : ShortComplex (CochainComplex.Plus C))
variable (h : (forgetSeq A).ShortExact)

theorem strict_zero (K : CochainComplex.Plus C) (l : ℤ)
    (z : K.obj.IsStrictlyGE l) (n : ℤ) (e : n < l) :
    IsZero ((derivedH F n).obj (Plus.Q.obj K)) := by
  have : (Plus.Q.obj K).IsGE l := (Plus.isGE_ι_obj_iff _ _).mp
    (inferInstanceAs ((Q.obj K.obj).IsGE l))
  exact below F _ l n e

include h in
theorem right_strict (m n : ℤ) (e : n < m) (t : A.X₁.obj.IsStrictlyGE (m+1)) :
    IsIso ((derivedH F n).map (Plus.Q.map A.g)) :=
  right_edge F _ (distinguished A h) n
    (strict_zero F A.X₁ _ t n (by omega)) (strict_zero F A.X₁ _ t (n+1) (by omega))

variable (K : CochainComplex.Plus C) (m n : ℤ) (e : n < m)
include e

theorem prefix_edge :
    IsIso ((derivedH F n).map (Plus.Q.map (upperCut K m).g)) :=
  right_strict F _ (upper_split K m).exact m n e (beyond_ge K m)
end Oka.Grauert.Hyper.Exchange
