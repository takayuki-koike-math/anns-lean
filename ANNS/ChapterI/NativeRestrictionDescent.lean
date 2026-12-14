module

public import ANNS.ChapterI.LinearOpenPresheafIntersection
public import ANNS.ChapterI.LinearOpenComplexLocalComparison
public import ANNS.ChapterI.NativePrimalPresheaf
public import ANNS.ChapterI.NativeOpenFlatRestriction

/-! # Descent of restriction isomorphisms through an arbitrary cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))



local instance restDescSpaceAdd (W : Opens M) : ∀ p,AddCommGroup (Open.Space A W p) := fun _ ↦ inferInstance
local instance restDescSpaceModule (W : Opens M) : ∀ p,Module ℂ (Open.Space A W p) := fun _ ↦ inferInstance
local instance restDescCycleAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).addCommGroup
local instance restDescCycleModule (W : Opens M) (p : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (d c hc A W) p) :=
  (NonnegativeCohomology.cycles (d c hc A W) p).module
local instance restDescAdd (W : Opens M) (p : ℕ) : AddCommGroup (Cohomology c hc A W p) :=
  Submodule.Quotient.addCommGroup _
local instance restDescModule (W : Opens M) (p : ℕ) : Module ℂ (Cohomology c hc A W p) :=
  Submodule.Quotient.module _

open NativeCechForms

def RestrictionIso (B W : Opens M) : Prop :=
  ∀ p, Bijective (cohomologyRestriction c hc A (W ⊓ B) W inf_le_left p)

theorem restrictionIso_of_le (B W : Opens M) (h : W ≤ B) : RestrictionIso c hc A B W := by
  intro p
  have aux : ∀ V : Opens M, ∀ e : V=W, Bijective (cohomologyRestriction c hc A V W e.le p) := by
    rintro V rfl
    exact (show (cohomologyRestriction c hc A V V le_rfl p : _ → _)=id from
      funext (cohomologyRestriction_refl c hc A V p)) ▸ bijective_id
  exact aux _ (inf_eq_left.mpr h)

variable [T2Space M] [SigmaCompactSpace M]

theorem restrictionIso_of_intersections (B : Opens M) {κ : Type*} (U : κ → Opens M)
    (h : ∀ i (t : Fin (i+1) → κ),RestrictionIso c hc A B (intersection U t)) :
    RestrictionIso c hc A B (ambient U) := by
  intro p
  let F := NativePrimalPresheaf.presheaf A
  let δ := NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A)
  exact LinearOpenComplex.localMap_bijective_of_intersections F
    (fun j ↦ (F j).intersect B) δ (fun j ↦ (δ j).intersect B)
    (fun j W α ↦ d_square c hc A W j α) (fun j W α ↦ d_square c hc A (W ⊓ B) j α)
    (fun j ↦ (F j).intoIntersection B)
    (fun _ W α ↦ Open.restriction_d A (c.nativePrimalConnection hc A) (W ⊓ B) W inf_le_left α) U
    (NativePrimalPresheaf.presheaf_augmentationExact A U)
    (fun j ↦ (F j).intersect_aug B U
      (NativePrimalPresheaf.presheaf_augmentationExact A (fun i ↦ U i ⊓ B) j))
    (NativePrimalPresheaf.presheaf_rows A U)
    (fun j ↦ (F j).intersect_rows B U (NativePrimalPresheaf.presheaf_rows A (fun i ↦ U i ⊓ B) j))
    h p

end ANNS.NativeOpenFlat
