module

public import Oka.HyperFocalComplex

/-! Formula for the underived homology comparison in the coordinates supplied by an isolated term. -/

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
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
open DerivedCategory
variable {K L : CochainComplex.Plus C} {n : ℤ}
variable (k : Isolated (K.obj.sc n)) (l : Isolated (L.obj.sc n))

variable [PreservesFiniteLimits F]

omit [HasDerivedCategory C] [HasDerivedCategory D] in
theorem focus_formula (S : ShortComplex C) (s : Isolated S) :
    hom F S = (focus (s.map F)).hom ≫ F.map (focus s).inv := by
  rw [← focus_map F s,assoc,← F.map_comp,Iso.hom_inv_id, F.map_id,comp_id]

@[reassoc]
theorem term_formula :
    (factorH D n).hom.app (F.mapCochainComplexPlus.obj K) ≫ hom F (K.obj.sc n) ≫
        F.map ((factorH C n).inv.app K) =
      (term (isolated_map F k)).hom ≫ F.map (term k).inv := by
  have e : (term k).inv = (focus k).inv ≫ (factorH C n).inv.app K := rfl
  erw [focus_formula F _ k, e,assoc (focus (k.map F)).hom,
    ← F.map_comp,← assoc _ (focus (k.map F)).hom]
  rfl
end Oka.Grauert.Hyper.Exchange
