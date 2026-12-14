module

public import ANNS.ChapterI.SmoothCoordinateOperators
public import ANNS.ChapterI.MultiIndexSeminorms

/-! # Continuous evaluation of every actual smooth coordinate derivative

The continuity is bounded by one of the existing compact derivative
seminorms. No norm is imposed on the Frechet space of smooth functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (K : CompactCover U) (y : E) (hy : y ∈ U)

def iteratedEvaluation (m : ℕ) : Space hU K →L[ℂ] (E [×m]→L[ℝ] ℂ) := by
  let j := (K.covers y hy).choose
  have hj : y ∈ K.sets j := (K.covers y hy).choose_spec
  let r := (ContinuousMap.evalCLM ℂ (⟨y,hj⟩ : K.sets j)).toLinearMap.comp (jetLinearMap hU K j m)
  refine ⟨r,?_⟩
  apply WithSeminorms.continuous_normedSpace_rng _ (withSeminorms hU K) r
  refine ⟨{(j,m)},1,?_⟩
  intro f
  simp only [one_smul,Finset.sup_singleton,coe_normSeminorm,Seminorm.comp_apply]
  exact norm_jet_le_seminorm hU K j m f hj

theorem iteratedEvaluation_apply (m : ℕ) (f : Space hU K) :
    iteratedEvaluation hU K y hy m f=iteratedFDeriv ℝ m f.val y :=
  iteratedFDerivWithin_of_isOpen m hU hy

variable {n m : ℕ} (b : Module.Basis (Fin n) ℝ E)

def partialEvaluation (α : SmoothPartials.MultiIndex n m) : Space hU K →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (SmoothPartials.canonicalDirections α)).comp
    ((coefficientsCLM b m).comp (iteratedEvaluation hU K y hy m))

theorem partialEvaluation_apply (α : SmoothPartials.MultiIndex n m) (f : Space hU K) :
    partialEvaluation hU K y hy b α f=SmoothPartials.coordinatePartial b α f.val y := by
  change (iteratedEvaluation hU K y hy m f) (b ∘ SmoothPartials.canonicalDirections α)=_
  rw [iteratedEvaluation_apply]
  exact (SmoothPartials.partial_eq_iteratedFDeriv b hU f.property.1 α hy).symm

end ANNS.SmoothFunctions
