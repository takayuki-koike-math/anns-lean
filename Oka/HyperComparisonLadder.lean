module

public import Oka.HyperTriangleSequence
public import Oka.HyperStrictNaturality
public import Oka.HyperLadderAdjoint

/-! Comparison over a square gives a morphism of long sequences on any two compatible short exact sequences of complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 177000
universe v u v' u' v₁ u₁ v₂ u₂ w w' w₁ w₂
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {S : Type u₁} [Category.{v₁} S] [Abelian S]
variable {T : Type u₂} [Category.{v₂} T] [Abelian T]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
variable [HasDerivedCategory.{w₁} S] [HasDerivedCategory.{w₂} T]
variable [EnoughInjectives C] [EnoughInjectives S] [EnoughInjectives T]
variable {J : S ⥤ T} {F : T ⥤ D} {G : S ⥤ C} {P : C ⥤ D}
variable [J.Additive] [F.Additive] [G.Additive] [P.Additive]
variable [IsIso (Hyper.comparison J F)] [IsIso (Hyper.comparison G P)]
open DerivedCategory
variable (z : J ⋙ F ≅ G ⋙ P)
variable [PreservesFiniteLimits P]
variable {A : ShortComplex (CochainComplex.Plus T)} {B : ShortComplex (CochainComplex.Plus S)}
variable (d : Diagram J A B) (a : (forgetSeq A).ShortExact) (b : (forgetSeq B).ShortExact)

@[reassoc]
theorem Diagram.act_boundary (n m : ℤ) (e : 1+n=m) :
    derivedLink F (delta A a) n m e ≫ act z d.left m =
      act z d.right n ≫ P.map (derivedLink G (delta B b) n m e) :=
  send_link P (exchangeIso z).hom n m e _ _ (d.boundary a b)

def Diagram.comparison : Ladder (longRow F A a) ((longRow G B b).map P) where
  left n := act z d.left n
  middle n := act z d.middle n
  right n := act z d.right n
  fst n := act_natural z _ _ n A.f B.f d.fst
  snd n := act_natural z _ _ n A.g B.g d.snd
  edge n m e := d.act_boundary z a b n m (by omega)

variable {H : D ⥤ C} (p : H ⊣ P)

def Diagram.transposed : Ladder ((longRow F A a).map H) (longRow G B b) :=
  (d.comparison z a b).adjoint p

def transposeAct {K : CochainComplex.Plus T} {U : CochainComplex.Plus S}
    (u : K ⟶ J.mapCochainComplexPlus.obj U) (n : ℤ) :
    H.obj ((derivedH F n).obj (Plus.Q.obj K)) ⟶ (derivedH G n).obj (Plus.Q.obj U) :=
  (p.homEquiv _ _).symm (act z u n)

include d a b in
theorem Diagram.middle_iso (h : ((longRow F A a).map H).Exact)
    (l : ∀ n, IsIso (transposeAct z p d.left n))
    (r : ∀ n, IsIso (transposeAct z p d.right n)) (n : ℤ) :
    IsIso (transposeAct z p d.middle n) :=
  (d.transposed z a b p).middle_iso h (long_exact G B b) n l r
end Oka.Grauert.Hyper.Exchange
