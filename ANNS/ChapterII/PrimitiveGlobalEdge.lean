module

public import ANNS.ChapterII.PrimitiveSmallClass

/-! # ANNS II.3.84. The open-set representatives give exactly the global period class of I.8.54. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open OrderedCech.TopologicalComparison.DegreeOne
open SmoothSingular Bundle NativeIdentityFlat NativeIdentityCanonical
open scoped ContDiff Manifold Simplicial
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {κ : Type} (U : κ → Opens M)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hU : Good U) (D : SmoothBundle.AdaptedCenters (E := E)
      (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) (hu : iSup U = ⊤)


open BundleConnection.Primal

def transfer (W : Opens M) (hw : W = ⊤) :
    NativeOpenFlat.Cohomology (cocycle M 1) (flat M 1) (atlas M 1 E) W 1 ≃ₗ[ℂ]
      ManifoldDeRham.Cohomology D 1 := by
  rw [hw]
  exact topScalarCohomologyEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D 1

theorem transfer_period (W : Opens M) (hw : W = ⊤)
    (a : NonnegativeCohomology.cycles
      (NativeOpenFlat.d (cocycle M 1) (flat M 1) (atlas M 1 E) W) 1) :
    ∃ z : Cy (simplicial E M),
      oneClass z = periodCohomology D 1 (transfer E D W hw
        (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square
          (cocycle M 1) (flat M 1) (atlas M 1 E) W) 1 a)) ∧
      ∀ σ : Simplex E M 1, z.val (toSimplicial σ) =
        openSimplexPeriod (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)
          D W σ (fun _ ↦ hw.ge trivial) a.val := by
  subst W
  let A := atlas M 1 E
  let c := cocycle M 1
  let hc := flat M 1
  let ht := transitions M 1
  let β := Open.globalEquiv A 1 a.val
  have hb : FlatPrimalDeRham.d c hc A 1 β = 0 :=
    (Open.globalEquiv_d A (c.nativePrimalConnection hc A) a.val).symm.trans
      ((congrArg (Open.globalEquiv A 2) a.property).trans (map_zero _))
  let η := scalarFormsEquiv c hc A ht D 1 β
  have hη : ManifoldDeRham.d D 1 η = 0 := by
    rw [show η = scalarFormsEquiv c hc A ht D 1 β from rfl,← scalarFormsEquiv_d,hb,map_zero]
  have hz : SimplicialCochains.differential (simplicial E M) ℂ 1 (periodCochain D 1 η) = 0 := by
    rw [← periodCochain_d,hη,map_zero]
  refine ⟨⟨periodCochain D 1 η,hz⟩,?_,?_⟩
  · unfold transfer
    simp only [eq_mpr_eq_cast,cast_eq]
    rfl
  · intro σ
    exact (periodCochain_apply D 1 η σ).trans
      (openSimplexPeriod_eq_global c hc A ht D ⊤ σ (fun _ ↦ trivial) a.val β (fun _ ↦ rfl)).symm

theorem global_edge (a : ScalarForm E U) :
    ∃ z : Cy (simplicial E M),
      oneClass z = periodCohomology D 1 (toGlobal E U D hu 1 (ScalarClass E U a)) ∧
      ∀ σ : Simplex E M 1, z.val (toSimplicial σ) = periodEdge E U D hu a σ :=
  transfer_period E D _ hu a

end ANNS.ChapterII.Primitive
