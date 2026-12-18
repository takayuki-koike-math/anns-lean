module

public import Oka.HyperComplexScalar

/-! Scalars compatible with an additive functor act compatibly on its actual derived cohomology maps. -/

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

include nr e in
theorem scalar_derivedH (K : CochainComplex.Plus C) (n : ℤ) :
    (derivedH F n).map (Plus.Q.map (termScalar s ns K)) =
      r ((derivedH F n).obj (Plus.Q.obj K)) := by
  obtain ⟨b,h⟩ := K.property
  obtain ⟨J,_,u,v⟩ := CochainComplex.Plus.exists_quasiIso_injective K b
  let L := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  have a (i : ℤ) : Injective (L.obj.X i) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj (J.obj.X i)))
  have : IsIso (Plus.Q.map u) := Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) _ v
  rw [← cancel_mono ((derivedH F n).map (Plus.Q.map u)),nr,← (derivedH F n).map_comp,
    ← Plus.Q.map_comp,termScalar_natural,Plus.Q.map_comp,(derivedH F n).map_comp,
    scalar_injective_complex F s ns r nr e L a]
end Oka.Grauert.Hyper
