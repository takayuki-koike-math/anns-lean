module

public import Oka.HyperAcyclic
public import Oka.DerivedSectionsVanishing

/-! An exact middle term is finite dimensional when both neighbours are, including after an exact functor. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

theorem ExactMiddle.comap {P : D → Prop} (p : ExactMiddle P)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology] :
    ExactMiddle (fun X : C => P (F.obj X)) where
  zero := fun h => p.zero (F.map_isZero h)
  of_iso := fun e => p.of_iso (F.mapIso e)
  exact := fun S h => p.exact (S.map F) (h.map F)

theorem finite_middle (S : ShortComplex (ModuleCat.{0} ℂ)) (e : S.Exact)
    (x : FiniteDimensional ℂ ↥S.X₁) (z : FiniteDimensional ℂ ↥S.X₃) :
    FiniteDimensional ℂ ↥S.X₂ := by
  apply Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom.rangeRestrict)
  · rw [LinearMap.exact_iff,LinearMap.ker_rangeRestrict,
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp e]
  · rintro ⟨_,w,rfl⟩
    exact ⟨w,rfl⟩

theorem finite_test : ExactMiddle (fun X : ModuleCat.{0} ℂ => FiniteDimensional ℂ ↥X) where
  zero := fun h => by
    let _ := ModuleCat.isZero_iff_subsingleton.mp h
    infer_instance
  of_iso := fun e h => e.toLinearEquiv.symm.finiteDimensional
  exact := finite_middle

theorem restrict_exact {A B : Type} [Ring A] [Ring B] (d : B →+* A) :
    (ModuleCat.restrictScalars.{0} d).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro T e
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
  apply Eq.symm
  apply LinearMap.exact_iff.mp
  have v : Function.Exact T.f.hom T.g.hom :=
    LinearMap.exact_iff.mpr ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp e).symm
  exact v

theorem restrict_test {A : Type} [Ring A] (d : ℂ →+* A) :
    ExactMiddle (fun X : ModuleCat.{0} A =>
      FiniteDimensional ℂ ↥((ModuleCat.restrictScalars d).obj X)) :=
  let _ := restrict_exact d
  finite_test.comap (ModuleCat.restrictScalars d)
end Oka.Grauert.Hyper
