module

public import Oka.DerivedSequence

/-! Naturality of mathlib's homology connecting morphism, by functoriality of its snake diagram. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {A Z : C}


open HomologicalComplex HomologicalComplex.HomologySequence

theorem square {D : Type*} [Category* D] [HasZeroMorphisms D] {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {L M : ShortComplex C} (η : F ⟶ G) (a : L ⟶ M) :
    F.mapShortComplex.map a ≫ M.mapNatTrans η =
      L.mapNatTrans η ≫ G.mapShortComplex.map a := by
  ext
  · exact η.naturality a.τ₁
  · exact η.naturality a.τ₂
  · exact η.naturality a.τ₃

variable {ι : Type*} {c : ComplexShape ι} {L M : ShortComplex (HomologicalComplex C c)}
variable (h : L.ShortExact) (k : M.ShortExact) (a : L ⟶ M) (i j : ι) (r : c.Rel i j)

def snakeMap : snakeInput h i j r ⟶ snakeInput k i j r where
  f₀ := (homologyFunctor C c i).mapShortComplex.map a
  f₁ := (opcyclesFunctor C c i).mapShortComplex.map a
  f₂ := (cyclesFunctor C c j).mapShortComplex.map a
  f₃ := (homologyFunctor C c j).mapShortComplex.map a
  comm₀₁ := square (natTransHomologyι C c i) a
  comm₁₂ := square (natTransOpCyclesToCycles C c i j) a
  comm₂₃ := square (natTransHomologyπ C c j) a

theorem delta_natural :
    h.δ i j r ≫ homologyMap a.τ₁ j = homologyMap a.τ₃ i ≫ k.δ i j r :=
  ShortComplex.SnakeInput.naturality_δ (snakeMap h k a i j r)

end Oka.Grauert.Horseshoe
