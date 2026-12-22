module

public import ANNS.ChapterIII.CartanSerreFinite
public import ANNS.ChapterII.DerivedDimensionShift

/-! # ANNS III.2, (197). Exact sequences of complex spaces under restriction of scalars -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII
set_option backward.defeqAttrib.useBackward true
namespace Scalar
variable {S : Type} [Ring S] (c : ℂ →+* S)
    {A B C D E : ModuleCat.{0} S}

abbrev scalars (M : ModuleCat.{0} S) : Module ℂ M := Module.compHom M c

def dim (M : ModuleCat.{0} S) : ℕ :=
  let _ := scalars c M
  Module.finrank ℂ M

def finite (M : ModuleCat.{0} S) : Prop :=
  let _ := scalars c M
  FiniteDimensional ℂ M

def convert (f : A ⟶ B) :
    let _ := scalars c A
    let _ := scalars c B
    A →ₗ[ℂ] B :=
  let _ := scalars c A
  let _ := scalars c B
  { f.hom.toAddMonoidHom with map_smul' := fun z x => map_smul f.hom (c z) x }

def transfer (e : A ≅ B) :
    let _ := scalars c A
    let _ := scalars c B
    A ≃ₗ[ℂ] B :=
  let _ := scalars c A
  let _ := scalars c B
  { convert c e.hom with
    invFun := e.inv
    left_inv := fun x => ConcreteCategory.congr_hom e.hom_inv_id x
    right_inv := fun x => ConcreteCategory.congr_hom e.inv_hom_id x }

theorem dim_eq (e : A ≅ B) : dim c A = dim c B :=
  let _ := scalars c A
  let _ := scalars c B
  (transfer c e).finrank_eq

theorem finite_eq (e : A ≅ B) (h : finite c A) : finite c B := by
  let _ := scalars c A
  let _ := scalars c B
  let _ : FiniteDimensional ℂ A := h
  exact Module.Finite.equiv (transfer c e)

theorem exact {f : A ⟶ B} {g : B ⟶ C} (h : ExactPair f g) :
    let _ := scalars c A
    let _ := scalars c B
    let _ := scalars c C
    LinearMap.range (convert c f) = LinearMap.ker (convert c g) := by
  let _ := scalars c A
  let _ := scalars c B
  let _ := scalars c C
  obtain ⟨hz,he⟩ := h
  ext y
  refine ⟨?_,(ShortComplex.moduleCat_exact_iff _).mp he y⟩
  rintro ⟨x,rfl⟩
  exact ConcreteCategory.congr_hom hz x

theorem zero_iff (a : ModuleCat.{0} S) (hf : finite c a) :
    dim c a = 0 ↔ Subsingleton a :=
  let _ := scalars c a
  let _ : FiniteDimensional ℂ a := hf
  Module.finrank_zero_iff

end Scalar

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex