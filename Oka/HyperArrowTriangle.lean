module

public import Oka.HyperCochainBoundary
public import Oka.HyperCone

/-! The mapping cone in the bounded-below category and its distinguished triangle, with the original morphism in the first slot. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.mappingCone
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : CochainComplex.Plus C} (φ : K ⟶ L)

abbrev diagramOf : ShortComplex (CochainComplex.Plus C) :=
  ShortComplex.mk φ (0 : L ⟶ L) (by simp)

def arrowCone : CochainComplex.Plus C := cone (diagramOf φ)

def arrowConeTerm (i : ℤ) : (arrowCone φ).obj.X i ≅ K.obj.X (i+1) ⊞ L.obj.X i :=
  coneTerm φ.hom i

def intoCone : L ⟶ arrowCone φ :=
  ObjectProperty.homMk (triangle φ.hom).mor₂

variable [HasDerivedCategory.{w} C]

def arrowTriangle : Triangle (Plus C) :=
  Triangle.mk (Plus.Q.map φ) (Plus.Q.map (intoCone φ))
    (ShiftedHom.map (connect (diagramOf φ)) Plus.Q)

theorem arrow_triangle_distinguished : arrowTriangle φ ∈ distTriang _ := by
  apply (Plus.ι.map_distinguished_iff _).mp
  simp only [arrowTriangle,CategoryTheory.Functor.mapTriangle_obj]
  change Triangle.mk _ _ (ShiftedHom.map (ShiftedHom.map (connect (diagramOf φ)) Plus.Q)
    Plus.ι) ∈ _
  rw [map_Q_ι,connect_ι]
  exact DerivedCategory.mappingCone_triangle_distinguished φ.hom
end Oka.Grauert.Hyper.Exchange
