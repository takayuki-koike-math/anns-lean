module

public import Oka.HyperCompositeIso
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! The mapping cone criterion for quasi-isomorphisms in an abelian category, with explicit control of its terms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated CochainComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {K L : CochainComplex C ℤ}

theorem acyclic_iff (K : CochainComplex C ℤ) :
    K.Acyclic ↔ IsZero (DerivedCategory.Q.obj K) := by
  constructor
  · intro h
    have v (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor C i).obj (DerivedCategory.Q.obj K)) :=
      (h i).isZero_homology.of_iso ((DerivedCategory.homologyFunctorFactors C i).app K)
    have z : IsIso (0 : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj K) :=
      (DerivedCategory.isIso_iff C _).mpr (fun i => (v i).isIso (v i) _)
    exact (IsZero.iff_id_eq_zero _).mpr
      (by rw [← IsIso.hom_inv_id (0 : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj K),zero_comp])
  · intro e i
    exact (K.exactAt_iff_isZero_homology i).mpr
      (((DerivedCategory.homologyFunctor C i).map_isZero e).of_iso
        ((DerivedCategory.homologyFunctorFactors C i).app K).symm)

theorem cone_iff (f : K ⟶ L) : (mappingCone f).Acyclic ↔ QuasiIso f :=
  (acyclic_iff _).trans (((DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)).isZero₃_iff_isIso₁
    (DerivedCategory.mappingCone_triangle_distinguished f)).trans
      (DerivedCategory.isIso_Q_map_iff_quasiIso C f))

def coneTerm (f : K ⟶ L) (i : ℤ) :
    (mappingCone f).X i ≅ (K.X (i+1) ⊞ L.X i) :=
  homotopyCofiber.XIsoBiprod f i (i+1) rfl
end Oka.Grauert.Hyper
