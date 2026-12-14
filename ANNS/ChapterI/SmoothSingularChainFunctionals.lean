module

public import ANNS.ChapterI.SmoothSingularDeRhamComparison
public import ANNS.ChapterI.SimplicialChainGenerators
public import ANNS.ChapterI.SimplicialUniversalCoefficients

/-! # Continuous periods on the actual integer smooth singular chains

The chain groups are mathlib's simplicial chain groups. Their finite
integer sums of the original simplex currents give continuous functionals
on the original smooth-form topology. Evaluation is the same function
cochain used by the proved de Rham period comparison.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle CategoryTheory
open scoped ContDiff Manifold Simplicial

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance chainPeriodModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance chainPeriodModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance chainPeriodModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance chainPeriodFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

def integerChainCurrent (p : ℕ) : SimplicialChains.Chain (simplicial E M) p →ₗ[ℤ]
    StrongDual ℂ (ManifoldDeRham.Space A p) :=
  SimplicialChains.lift (simplicial E M) p (fun s ↦ current A ((simplexEquiv p).symm s))

theorem integerChainCurrent_generator (p : ℕ) (s : (simplicial E M) _⦋p⦌) :
    integerChainCurrent A p (SimplicialChains.generator (simplicial E M) s)=
      current A ((simplexEquiv p).symm s) :=
  SimplicialChains.lift_generator _ _ _ _

theorem integerChainCurrent_apply (p : ℕ) (z : SimplicialChains.Chain (simplicial E M) p)
    (α : ManifoldDeRham.Space A p) :
    integerChainCurrent A p z α=
      (SimplicialCochains.functionEquiv (simplicial E M) ℂ p).symm (periodCochain A p α) z := by
  let f : SimplicialChains.Chain (simplicial E M) p →ₗ[ℤ] ℂ :=
    { toFun := fun z ↦ integerChainCurrent A p z α
      map_add' x y := by simp only [map_add,add_apply]
      map_smul' k x := by simp only [map_smul,smul_apply,RingHom.id_apply] }
  have h : f=(SimplicialCochains.functionEquiv (simplicial E M) ℂ p).symm (periodCochain A p α) := by
    apply SimplicialChains.linearMap_ext
    intro s
    change integerChainCurrent A p (SimplicialChains.generator (simplicial E M) s) α=_
    rw [integerChainCurrent_generator]
    exact (SimplicialCochains.functionEquiv_symm_generator (simplicial E M) ℂ p (periodCochain A p α) s).symm
  exact LinearMap.congr_fun h z

abbrev IntegerCycles (p : ℕ) :=
  ((SimplicialCochains.integerComplex (simplicial E M)).sc p).g.hom.ker

local instance integerCyclesModule (p : ℕ) : Module ℤ (IntegerCycles (E := E) (M := M) p) :=
  ((SimplicialCochains.integerComplex (simplicial E M)).sc p).g.hom.ker.module

def cyclePeriod (p : ℕ) (z : IntegerCycles (E := E) (M := M) p) :
    StrongDual ℂ (ManifoldDeRham.cycles A p) :=
  (integerChainCurrent A p z.val).comp (ManifoldDeRham.cycles A p).subtypeL

theorem cyclePeriod_evaluation (p : ℕ) (z : IntegerCycles (E := E) (M := M) p)
    (α : ManifoldDeRham.cycles A p) :
    cyclePeriod A p z α=
      SimplicialCochains.quotientEvaluationEquiv (simplicial E M) ℂ p
        (periodCohomology A p (ManifoldDeRham.classOf A p α)) (Submodule.Quotient.mk z) := by
  change integerChainCurrent A p z.val α.val=_
  rw [integerChainCurrent_apply]
  rfl

end ANNS.SmoothSingular
