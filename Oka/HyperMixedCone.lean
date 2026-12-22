module

public import Oka.HyperCochainBoundary

/-! A map from one short complex to the image of another induces a comparison of mapping cones, even when the functor is not exact. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.mappingCone
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 122000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (J : C ⥤ D) [J.Additive]
variable {S : ShortComplex (CochainComplex D ℤ)}
variable {T : ShortComplex (CochainComplex C ℤ)}
variable (φ : S ⟶ T.map (J.mapHomologicalComplex (.up ℤ)))

def acrossCone :
    CochainComplex.mappingCone S.f ⟶
      (J.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.mappingCone T.f) :=
  CochainComplex.mappingCone.map S.f _ φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫
    (mapHomologicalComplexIso T.f J).inv

@[reassoc]
theorem across_desc :
    acrossCone J φ ≫ (J.mapHomologicalComplex (.up ℤ)).map (descShortComplex T) =
      descShortComplex S ≫ φ.τ₃ := by
  rw [← mapHomologicalComplexIso_hom_descShortComplex]
  unfold acrossCone
  rw [assoc,Iso.inv_hom_id_assoc]
  exact descShortComplex_naturality φ

@[reassoc]
theorem across_shift :
    (triangle S.f).mor₃ ≫ φ.τ₁⟦(1 : ℤ)⟧' =
      acrossCone J φ ≫
        ShiftedHom.map (triangle T.f).mor₃ (J.mapHomologicalComplex (.up ℤ)) := by
  unfold acrossCone ShiftedHom.map
  erw [CochainComplex.mappingCone.map_δ,assoc,Iso.inv_hom_id_assoc]
  exact (triangleMap S.f _ φ.τ₁ φ.τ₂ φ.comm₁₂.symm).comm₃
end Oka.Grauert.Hyper.Exchange

