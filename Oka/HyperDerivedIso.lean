module

public import Oka.HyperStrictSquare
public import Oka.HyperComposite

/-! An isomorphism of additive functors induces an isomorphism on bounded-below derived categories respecting the shift. -/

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
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (e : F ≅ G)

def derivedIso : F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus where
  hom := e.hom.rightDerivedFunctorPlus
  inv := e.inv.rightDerivedFunctorPlus
  hom_inv_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp,e.hom_inv_id,
    NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp,e.inv_hom_id,
    NatTrans.rightDerivedFunctorPlus_id]

instance derivedIso_shift : (derivedIso e).hom.CommShift ℤ :=
  inferInstanceAs (e.hom.rightDerivedFunctorPlus.CommShift ℤ)
end Oka.Grauert.Hyper.Exchange
