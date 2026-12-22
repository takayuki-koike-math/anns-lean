module

public import Oka.HyperAdjointEdge

/-! A natural transformation of derived functors gives a comparison on cohomology for diagrams A ⟶ J U. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 167000
universe v u v' u' v₁ u₁ v₂ u₂ w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (P : C ⥤ D) [P.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C] [PreservesFiniteLimits P]
open DerivedCategory
variable {S : Type u₁} [Category.{v₁} S] [HasShift S ℤ]
variable {T : Type u₂} [Category.{v₂} T] [HasShift T ℤ]
variable {J : S ⥤ T} {F : T ⥤ Plus D} {G : S ⥤ Plus C}
variable (σ : J ⋙ F ⟶ G ⋙ P.rightDerivedFunctorPlus)
variable {A B : T} {U V : S} {r : ℤ} (n m : ℤ) (e : r+n=m)

def arrow (u : A ⟶ J.obj U) : F.obj A ⟶ P.rightDerivedFunctorPlus.obj (G.obj U) :=
  F.map u ≫ σ.app U

def send (u : A ⟶ J.obj U) (n : ℤ) :
    coh (F.obj A) n ⟶ P.obj (coh (G.obj U) n) :=
  over P (arrow P σ u) n

variable {u : A ⟶ J.obj U} {v : B ⟶ J.obj V}

omit [PreservesFiniteLimits P] [HasShift S ℤ] [HasShift T ℤ] in
theorem arrow_natural (a : A ⟶ B) (b : U ⟶ V) (h : a ≫ v = u ≫ J.map b) :
    F.map a ≫ arrow P σ v = arrow P σ u ≫ P.rightDerivedFunctorPlus.map (G.map b) := by
  unfold arrow
  rw [← F.map_comp_assoc,h,F.map_comp,assoc,assoc]
  exact congrArg (fun w => F.map u ≫ w) (σ.naturality b)

omit [HasShift S ℤ] [HasShift T ℤ] in
@[reassoc]
theorem send_natural (a : A ⟶ B) (b : U ⟶ V) (h : a ≫ v = u ≫ J.map b) :
    (Plus.homologyFunctor D n).map (F.map a) ≫ send P σ v n =
      send P σ u n ≫ P.map ((Plus.homologyFunctor C n).map (G.map b)) :=
  over_natural P n _ _ (arrow_natural P σ a b h)

variable [J.CommShift ℤ] [F.CommShift ℤ] [G.CommShift ℤ] [σ.CommShift ℤ]

omit [PreservesFiniteLimits P] in
theorem arrow_shift (a : A ⟶ B⟦r⟧) (b : U ⟶ V⟦r⟧)
    (h : a ≫ v⟦r⟧' = u ≫ ShiftedHom.map b J) :
    ShiftedHom.map a F ≫ (arrow P σ v)⟦r⟧' =
      arrow P σ u ≫ ShiftedHom.map (ShiftedHom.map b G) P.rightDerivedFunctorPlus := by
  unfold arrow
  rw [CategoryTheory.Functor.map_comp,← assoc]
  have g : ShiftedHom.map a F ≫ (F.map v)⟦r⟧' = F.map u ≫ ShiftedHom.map (ShiftedHom.map b J) F := by
    unfold ShiftedHom.map
    rw [assoc,← F.commShiftIso_hom_naturality,← F.map_comp_assoc,h,F.map_comp,assoc]
    rfl
  rw [g,assoc,assoc,square₂ b _ _ _ _ σ]

@[reassoc]
theorem send_link (a : A ⟶ B⟦r⟧) (b : U ⟶ V⟦r⟧)
    (h : a ≫ v⟦r⟧' = u ≫ ShiftedHom.map b J) :
    link (ShiftedHom.map a F) n m e ≫ send P σ v m =
      send P σ u n ≫ P.map (link (ShiftedHom.map b G) n m e) :=
  over_link P n m e _ _ (arrow_shift P σ a b h)
end Oka.Grauert.Hyper.Exchange
