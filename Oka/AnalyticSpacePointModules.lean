module

public import Oka.AnalyticSpacePointLinear
public import Oka.AnalyticSpaceLerayClasses

/-! The single stalk determines all arrows over the analytic point. Every epimorphism splits there and every Godement class map to a point splits. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace PointModule
variable {M N P : SheafOfModules.{0} pt.R}

def realize (p : pt) (u : G pt.scalars M p →ₗ[ℂ] G pt.scalars N p) : M ⟶ N :=
  fromFamily fun x => (Subsingleton.elim p x) ▸ u

theorem realize_apply (p : pt) (u : G pt.scalars M p →ₗ[ℂ] G pt.scalars N p)
    (z : G pt.scalars M p) : morph pt.scalars p (realize p u) z = u z :=
  fromFamily_apply _ _ _

def equivalence (M N : SheafOfModules.{0} pt.R) (p : pt) :
    (M ⟶ N) ≃ (G pt.scalars M p →ₗ[ℂ] G pt.scalars N p) where
  toFun := morph pt.scalars p
  invFun := realize p
  left_inv _ := ext p (realize_apply p _)
  right_inv u := LinearMap.ext (realize_apply p u)

def iso (p : pt) (u : G pt.scalars M p ≃ₗ[ℂ] G pt.scalars N p) : M ≅ N where
  hom := realize p u.toLinearMap
  inv := realize p u.symm.toLinearMap
  hom_inv_id := by
    apply ext p
    intro z
    rw [ComplexStalk.comp,realize_apply,realize_apply,ComplexStalk.id]
    exact u.symm_apply_apply z
  inv_hom_id := by
    apply ext p
    intro z
    rw [ComplexStalk.comp,realize_apply,realize_apply,ComplexStalk.id]
    exact u.apply_symm_apply z

def sectionOf (a : M ⟶ N) [Epi a] : SplitEpi a := by
  let w := morph pt.scalars star a
  have h : Function.Surjective w := onto pt.scalars star a
  let b := w.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  refine ⟨realize star b.choose,ext star ?_⟩
  intro z
  rw [ComplexStalk.comp,realize_apply,ComplexStalk.id]
  exact DFunLike.congr_fun b.choose_spec z

theorem lifts {X : AnalyticSpace} (f : X ⟶ pt) (M : SheafOfModules.{0} X.R) :
    LeraySplitting.HasLifts f M := by
  intro q
  let _ := LeraySplitting.classes_epi f M q
  exact ⟨sectionOf _⟩
end PointModule
end Oka.Grauert.AnalyticSpace
