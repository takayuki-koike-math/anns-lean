module

public import Oka.AnalyticSpacePointModules
public import Oka.AnalyticSpaceProjectionRetract
public import Oka.AnalyticSpaceBasePointFinite
public import Oka.SharpStalk

/-! Finite type modules over the reduced point split off finite sums of the structure sheaf. Their projection formula holds for arbitrary direct images. -/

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

open _root_.Oka.Grauert.Nullstellensatz

def toUnit (p : pt) : ℂ →ₗ[ℂ] G pt.scalars (SheafOfModules.unit pt.R) p :=
  LinearMap.toSpanSingleton ℂ _ (unitMap pt.scalars p 1)

theorem toUnit_apply (p : pt) (z : ℂ) :
    toUnit p z = unitMap pt.scalars p (pt.scalarAt p z) := by
  let _ := structureAt pt.scalars (SheafOfModules.unit pt.R) p
  change z • unitMap pt.scalars p 1 = _
  rw [← StalkModule.constant_action]
  change (pt.scalarAt p z) • unitMap pt.scalars p 1 = _
  rw [← map_smul,smul_eq_mul,mul_one]

def unitIso (p : pt) : ℂ ≃ₗ[ℂ] G pt.scalars (SheafOfModules.unit pt.R) p := by
  refine LinearEquiv.ofBijective (toUnit p) ⟨?_,?_⟩
  · intro z w h
    rw [toUnit_apply,toUnit_apply] at h
    have e := (unitMap_bijective pt.scalars p).injective h
    simpa only [residue_scalar] using congrArg (pt.residue p) e
  · intro z
    obtain ⟨x,rfl⟩ := (unitMap_bijective pt.scalars p).surjective z
    obtain ⟨t,rfl⟩ := pt_scalar p x
    exact ⟨t,toUnit_apply p t⟩

def evaluate (p : pt) (x : G pt.scalars M p) :
    (M ⟶ N) →+ G pt.scalars N p where
  toFun a := morph pt.scalars p a x
  map_zero' := by
    obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens pt) from trivial)
    rw [morph_germ]
    exact ComplexStalk.at_zero pt.scalars h
  map_add' := by
    intro a b
    obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens pt) from trivial)
    rw [morph_germ,morph_germ,morph_germ]
    exact ComplexStalk.at_add pt.scalars h (action a U s) (action b U s)

theorem summand (h : M.IsFiniteType) : Projection.FiniteSummand (Y := pt) M := by
  let _ := BaseChange.point_finite M h star
  let b := Module.finBasis ℂ (G pt.scalars M star)
  let d := unitIso star
  let a := fun t => realize star (d.toLinearMap.comp (b.coord t))
  let i := fun t => realize star
    ((LinearMap.toSpanSingleton ℂ _ (b t)).comp d.symm.toLinearMap)
  refine ⟨_,a,i,ext star ?_⟩
  intro x
  change evaluate star x (∑ t, a t ≫ i t) = _
  rw [map_sum,ComplexStalk.id,← b.sum_repr x]
  apply Finset.sum_congr rfl
  intro t _
  change morph pt.scalars star (a t ≫ i t) _ = _
  rw [ComplexStalk.comp,realize_apply,realize_apply]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    LinearMap.toSpanSingleton_apply,Module.Basis.coord_apply,Module.Basis.sum_repr]

theorem projection {X : AnalyticSpace} (f : X ⟶ pt) (L : SheafOfModules.{0} X.R)
    (q : ℕ) (h : M.IsFiniteType) : IsIso (Projection.arrow f M L q) :=
  Projection.summand q (summand h)
end PointModule
end Oka.Grauert.AnalyticSpace
