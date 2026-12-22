module

public import ANNS.ChapterIII.KazamaSectionOverlap

/-! # ANNS III.2.199. Actual first right derived cohomology as the two-chart cokernel -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

def connecting (U : Opens ℂ) : O A hu (intersection A hu U) →ₗ[ℂ] sheafH A hu U 1 :=
  obstructionLinear (X:=base A hu) (ringModule A hu) (firstRegion A hu U) (secondRegion A hu U)

theorem connecting_onto (U : Opens ℂ) : Surjective (connecting A hu U) :=
  onto_linear (X:=base A hu) (M:=ringModule A hu)
    ((coherent_iff_oka (ringModule A hu)).mp (complexSpace A hu).coherent)
    ((Bump.open_stein_iff (complexSpace A hu)).mpr (first_stein A hu U))
    ((Bump.open_stein_iff (complexSpace A hu)).mpr (second_stein A hu U))

theorem neg_diff_range {X : Oka.Grauert.AnalyticSpace} (M : SheafOfModules.{0} X.R)
    (P Q : Opens X) :
    let _ := atOpenScalars (X:=X) M (P ⊔ Q) 1
    LinearMap.range (-diff (X:=X) M P Q) = LinearMap.ker (obstructionLinear (X:=X) M P Q) := by
  let _ := atOpenScalars (X:=X) M (P ⊔ Q) 1
  exact (LinearMap.range_neg _).trans (diff_range (X:=X) (M:=M) (U:=P) (V:=Q))

theorem connecting_kernel (U : Opens ℂ) :
    LinearMap.range (boundary A hu U) = LinearMap.ker (connecting A hu U) :=
  neg_diff_range (X:=base A hu) (ringModule A hu) (firstRegion A hu U) (secondRegion A hu U)

def representOne : E1 A U →ₗ[ℂ] sheafH A hu U 1 :=
  (connecting A hu U).comp (overlapIso A hu c).symm.toLinearMap

theorem representOne_apply (g : E1 A U) :
    representOne A hu c g = connecting A hu U (assemble A hu c g) := rfl

theorem representOne_onto : Surjective (representOne A hu c) :=
  (connecting_onto A hu U).comp (overlapIso A hu c).symm.surjective

theorem representOne_overlap (f : O A hu (intersection A hu U)) :
    representOne A hu c (overlaps A hu c f) = connecting A hu U f :=
  congrArg (connecting A hu U) ((overlapIso A hu c).symm_apply_apply f)

theorem exactOne : (differential A (c hu)).range = LinearMap.ker (representOne A hu c) := by
  ext g
  obtain ⟨s,rfl⟩ := (overlapIso A hu c).surjective g
  change (∃ z, differential A (c hu) z = overlaps A hu c s) ↔
    representOne A hu c (overlaps A hu c s) = 0
  rw [representOne_overlap,← LinearMap.mem_ker,← connecting_kernel]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨f,rfl⟩ := (pieces A hu U).surjective z
    exact ⟨f,overlap_inj A hu c ((boundary_chart A hu c f).trans h)⟩
  rintro ⟨f,rfl⟩
  exact ⟨pieces A hu U f,(boundary_chart A hu c f).symm⟩

def toSheafOne : One A (c hu) ≃ₗ[ℂ] sheafH A hu U 1 :=
  (Submodule.quotEquivOfEq _ _ (exactOne A hu c)).trans
    ((representOne A hu c).quotKerEquivOfSurjective (representOne_onto A hu c))

theorem toSheafOne_apply (g : E1 A U) :
    toSheafOne A hu c (classOne A (c hu) g) = representOne A hu c g :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ (representOne_onto A hu c) g

def firstCohomology : sheafH A hu U 1 ≃ₗ[ℂ] Coker (c hu) :=
  (toSheafOne A hu c).symm.trans (oneIso A c hu).toLinearEquiv

theorem firstCohomology_apply (g : E1 A U) :
    firstCohomology A hu c (representOne A hu c g) =
      proj (c hu) (bandMean A.pos A.seam g.2 - bandMean A.mpos A.middle g.1) := by
  rw [← toSheafOne_apply]
  exact congrArg (oneIso A c hu) ((toSheafOne A hu c).symm_apply_apply _)

end ANNS.ChapterIII.Kazama.Suspension

