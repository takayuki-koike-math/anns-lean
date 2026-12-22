module

public import Oka.HyperComplexNatural
public import Oka.DerivedScalar

/-! Natural scalar actions on bounded-below cochain complexes and their cohomology in integer degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open HomologicalComplex DerivedCategory
variable (s : ∀ M : C, M ⟶ M)
variable (ns : ∀ {M N : C} (u : M ⟶ N), s M ≫ u = u ≫ s N)
variable (r : ∀ M : D, M ⟶ M)
variable (nr : ∀ {M N : D} (u : M ⟶ N), r M ≫ u = u ≫ r N)
variable (e : ∀ M, F.map (s M) = r (F.obj M))
variable {K L : CochainComplex.Plus C}

def termScalar (ns : ∀ {M N : C} (u : M ⟶ N), s M ≫ u = u ≫ s N)
    (K : CochainComplex.Plus C) : K ⟶ K :=
  ObjectProperty.homMk (HomologicalComplex.Hom.mk (fun i => s (K.obj.X i))
    (fun _ _ _ => ns _))

omit [HasDerivedCategory C] [EnoughInjectives C] in
@[reassoc]
theorem termScalar_natural (u : K ⟶ L) : termScalar s ns K ≫ u = u ≫ termScalar s ns L := by
  apply ObjectProperty.hom_ext
  ext i : 1
  exact ns (u.hom.f i)

omit [HasDerivedCategory D] in
include nr in
theorem cochain_scalar {U : CochainComplex D ℤ} (φ : U ⟶ U) (n : ℤ)
    (v : φ.f n = r (U.X n)) :
    homologyMap φ n = r (U.homology n) := by
  have h : cyclesMap φ n = r (U.cycles n) := by
    rw [← cancel_mono (U.iCycles n),cyclesMap_i,v,nr]
  rw [← cancel_epi (U.homologyπ n),homologyπ_naturality,h,nr]

include nr e in
theorem scalar_injective_complex (K : CochainComplex.Plus C)
    (a : ∀ i, Injective (K.obj.X i)) (n : ℤ) :
    (derivedH F n).map (Plus.Q.map (termScalar s ns K)) =
      r ((derivedH F n).obj (Plus.Q.obj K)) := by
  rw [← cancel_mono (complexIso F K a n).hom,complexIso_natural F _ a a,nr,
    cochain_scalar r nr _ n (e (K.obj.X n))]
end Oka.Grauert.Hyper
