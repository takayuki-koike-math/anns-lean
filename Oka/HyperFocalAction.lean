module

public import Oka.HyperFocalUnit
public import Oka.HyperStrictNaturality

/-! At an isolated degree, passage to the derived square intertwines the termwise action with the cohomological action. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 118000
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
variable {K L : CochainComplex.Plus T} {U V : CochainComplex.Plus S}
variable (u : K ⟶ J.mapCochainComplexPlus.obj U)
variable [PreservesFiniteLimits P]
variable {n : ℤ} (k : Isolated (K.obj.sc n)) (w : Isolated (U.obj.sc n))

@[reassoc]
theorem termUnit_act :
    termUnit F k ≫ act z u n =
      F.map (u.hom.f n) ≫ z.hom.app (U.obj.X n) ≫ P.map (termUnit G w) := by
  let t := isolated_map P (isolated_map G w)
  have a : (original z u).hom.f n =
      F.map (u.hom.f n) ≫ z.hom.app (U.obj.X n) := rfl
  unfold termUnit
  erw [assoc (term (isolated_map F k)).inv, act_unit,
    term_formula_assoc P (isolated_map G w),
    term_natural_assoc (isolated_map F k) t (original z u), Iso.inv_hom_id_assoc, a,
    ← P.map_comp,assoc]
end Oka.Grauert.Hyper.Exchange
