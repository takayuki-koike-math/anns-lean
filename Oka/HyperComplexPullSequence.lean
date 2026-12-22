module

public import Oka.HyperComparisonLadder

/-! Degreewise split sequences of bounded-below complexes stay exact after any additive functor, including ordinary pullback. -/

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
variable (F : C ⥤ D) [F.Additive]
variable (S : ShortComplex (CochainComplex.Plus C))

theorem complex_additive : F.mapCochainComplexPlus.Additive := by
  have : (F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D).Additive :=
    CategoryTheory.Functor.additive_of_iso F.mapCochainComplexPlusCompι.symm
  exact CategoryTheory.Functor.additive_of_comp_faithful _ (CochainComplex.Plus.ι D)

attribute [local instance] complex_additive

abbrev mappedSeq := S.map F.mapCochainComplexPlus

def SplitDegrees : Prop :=
  ∀ n : ℤ, Nonempty (((forgetSeq S).map (HomologicalComplex.eval C (.up ℤ) n)).Splitting)

variable {S}

theorem SplitDegrees.exact (h : SplitDegrees S) : (forgetSeq S).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => (h n).some.shortExact

theorem SplitDegrees.map (h : SplitDegrees S) : SplitDegrees (mappedSeq F S) :=
  fun n => ⟨((h n).some.map F)⟩
end Oka.Grauert.Hyper.Exchange
