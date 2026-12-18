module

public import Oka.CohomologyRowFactor

/-! The coordinate identities of a binary biproduct after an additive functor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
open scoped ENat
variable {C : Type 1} [Category.{0} C] [Abelian C]
variable {X Y : C} {S T : ShortComplex C}
variable (F : C ⥤ ModuleCat.{0} ℂ) [F.Additive]

theorem pair (x : F.obj X) (y : F.obj Y) :
    ∃ z : F.obj (X ⊞ Y), (F.map biprod.fst).hom z = x ∧ (F.map biprod.snd).hom z = y := by
  refine ⟨(F.map biprod.inl).hom x + (F.map biprod.inr).hom y,?_,?_⟩
  · rw [map_add,← LinearMap.comp_apply,← ModuleCat.hom_comp,← Functor.map_comp,
      biprod.inl_fst,F.map_id,← LinearMap.comp_apply,← ModuleCat.hom_comp,
      ← Functor.map_comp,biprod.inr_fst,F.map_zero]
    simp
  · rw [map_add,← LinearMap.comp_apply,← ModuleCat.hom_comp,← Functor.map_comp,
      biprod.inl_snd,F.map_zero,← LinearMap.comp_apply,← ModuleCat.hom_comp,
      ← Functor.map_comp,biprod.inr_snd,F.map_id]
    simp

theorem joint (z : F.obj (X ⊞ Y)) (h : (F.map biprod.fst).hom z = 0)
    (k : (F.map biprod.snd).hom z = 0) : z = 0 := by
  have t := congrArg (fun u => (F.map u).hom z) (biprod.total (X := X) (Y := Y))
  simp only [F.map_add,F.map_comp,F.map_id,ModuleCat.hom_add,LinearMap.add_apply,
    ModuleCat.hom_comp,LinearMap.comp_apply,h,k,map_zero,zero_add] at t
  exact t.symm

def matrix (v : S ⟶ T) : S.X₂ ⊞ T.X₁ ⟶ S.X₃ ⊞ T.X₂ :=
  biprod.lift (biprod.fst ≫ S.g) (biprod.fst ≫ v.τ₂ + biprod.snd ≫ T.f)

omit [F.Additive] in
theorem first (v : S ⟶ T) (x : F.obj (S.X₂ ⊞ T.X₁)) :
    (F.map biprod.fst).hom ((F.map (matrix v)).hom x) =
      (F.map S.g).hom ((F.map biprod.fst).hom x) := by
  rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← Functor.map_comp,matrix,
    biprod.lift_fst,Functor.map_comp,ModuleCat.hom_comp,LinearMap.comp_apply]

theorem second (v : S ⟶ T) (x : F.obj (S.X₂ ⊞ T.X₁)) :
    (F.map biprod.snd).hom ((F.map (matrix v)).hom x) =
      (F.map v.τ₂).hom ((F.map biprod.fst).hom x) +
      (F.map T.f).hom ((F.map biprod.snd).hom x) := by
  rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← Functor.map_comp,matrix,biprod.lift_snd]
  simp only [F.map_add,F.map_comp,ModuleCat.hom_add,LinearMap.add_apply,
    ModuleCat.hom_comp,LinearMap.comp_apply]
end Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
