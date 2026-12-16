module

public import ANNS.ChapterII.PeriodEdgeConstant

/-! # ANNS II.3.81–84. The vertical edge is the actual global Stokes period cochain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped ContDiff Manifold Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open OrderedCech.TopologicalComparison OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M)

open SmoothSingular
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

open Bundle NativeIdentityFlat NativeIdentityCanonical
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open BundleConnection.Primal

def transfer (W : Opens M) (hw : W = ⊤) (m : ℕ) :
    NativeOpenFlat.Cohomology (cocycle M 1) (flat M 1) (atlas M 1 E) W m ≃ₗ[ℂ]
      ManifoldDeRham.Cohomology D m := by
  rw [hw]
  exact topScalarCohomologyEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D m

theorem transfer_period (W : Opens M) (hw : W = ⊤) (m : ℕ)
    (a : NonnegativeCohomology.cycles
      (NativeOpenFlat.d (cocycle M 1) (flat M 1) (atlas M 1 E) W) m) :
    ∃ z : CC (simplicial E M) m,
      complexClass _ m z = periodCohomology D m (transfer E D W hw m
        (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square
          (cocycle M 1) (flat M 1) (atlas M 1 E) W) m a)) ∧
      ∀ σ : Simplex E M m, z.val (toSimplicial σ) =
        openSimplexPeriod (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)
          D W σ (fun _ ↦ hw.ge trivial) a.val := by
  subst W
  let A := atlas M 1 E
  let c := cocycle M 1
  let hc := flat M 1
  let ht := transitions M 1
  let β := Open.globalEquiv A m a.val
  have hb : FlatPrimalDeRham.d c hc A m β = 0 :=
    (Open.globalEquiv_d A (c.nativePrimalConnection hc A) a.val).symm.trans
      ((congrArg (Open.globalEquiv A (m+1)) a.property).trans (map_zero _))
  let η := scalarFormsEquiv c hc A ht D m β
  have hη : ManifoldDeRham.d D m η = 0 := by
    rw [show η = scalarFormsEquiv c hc A ht D m β from rfl,← scalarFormsEquiv_d,hb,map_zero]
  have hz : SimplicialCochains.differential (simplicial E M) ℂ m (periodCochain D m η) = 0 := by
    rw [← periodCochain_d,hη,map_zero]
  refine ⟨⟨periodCochain D m η,hz⟩,?_,?_⟩
  · unfold transfer
    simp only [eq_mpr_eq_cast,cast_eq]
    rfl
  · intro σ
    exact (periodCochain_apply D m η σ).trans
      (openSimplexPeriod_eq_global c hc A ht D ⊤ σ (fun _ ↦ trivial) a.val β (fun _ ↦ rfl)).symm


abbrev forms (m : ℕ) := NonnegativeCohomology.cycles
  (NativeOpenFlat.d (cocycle M 1) (flat M 1) (atlas M 1 E) (NativeCechForms.ambient U)) m

abbrev formClass (m : ℕ) := NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square
  (cocycle M 1) (flat M 1) (atlas M 1 E) (NativeCechForms.ambient U)) m

variable (hu : iSup U = ⊤)

theorem global_image (m : ℕ) (a : forms U E m) :
    ∃ v : CC (simplicial E M) m, complexClass _ m v =
        periodCohomology D m (Primitive.toGlobal E U D hu m (formClass U E m a)) ∧
      (periodHom U E D).ambient (NativeCechFlat.globalTotalCycle
        (cocycle M 1) (flat M 1) (atlas M 1 E) U m a).val =
        (unionCycle (smooth U E) m (pull (union (smooth U E)).ι m (toSC v))).val := by
  obtain ⟨v,hv,hσ⟩ := transfer_period E D (NativeCechForms.ambient U) hu m a
  refine ⟨v,hv,?_⟩
  change (periodHom U E D).ambient (single (formTerms U E) 0 m
    (NativeCechForms.augmentation (atlas M 1 E) U m a.val)) =
    single (Terms (smooth U E)) 0 m _
  rw [(periodHom U E D).ambient_single]
  apply congrArg (single (Terms (smooth U E)) 0 m)
  funext t σ
  let V := NativeCechForms.intersection U t
  let W := NativeCechForms.ambient U
  let j : V ≤ W := NativeCechForms.intersection_le_ambient U t
  let s := (intoOpen U E t).app _ σ
  have hs := simplexOfSubset_mem (E := E) (M := M) (U := (V : Set M)) s
  have ht : toSimplicial (simplexOfSubset s) = s.val := (simplexEquiv m).apply_symm_apply s.val
  change openSimplexPeriod (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1)
    D V (simplexOfSubset s) hs (Open.restriction (atlas M 1 E) V W j a.val) = v.val s.val
  rw [← ht,hσ]
  apply openSimplexPeriod_congr
  intro x
  exact Open.restriction_apply (atlas M 1 E) _ _ j a.val (hs x)

end ANNS.ChapterII.CechPeriod
