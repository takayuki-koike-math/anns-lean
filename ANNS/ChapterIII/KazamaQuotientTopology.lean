module

public import ANNS.ChapterIII.KazamaCohomologyOne

/-! # ANNS III.2.199. Kernel-quotient topology on the right derived group from the two-set Leray cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1430000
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

section Transport
variable {E D : Type} [AddCommGroup E] [AddCommGroup D] [Module ℂ E] [Module ℂ D]
  [TopologicalSpace E]

abbrev via (e : E ≃ₗ[ℂ] D) : TopologicalSpace D := TopologicalSpace.induced e.symm inferInstance

def viaIso (e : E ≃ₗ[ℂ] D) : let _ := via e; E ≃L[ℂ] D := by
  let _ := via e
  exact { e with
    continuous_toFun := continuous_induced_rng.mpr
      (continuous_id.congr fun x => (e.symm_apply_apply x).symm)
    continuous_invFun := continuous_induced_dom }

end Transport

/-- Formula (218) for this two-member cover, by the explicit
    Mayer–Vietoris comparison. No closure is taken. -/
abbrev oneTopology : TopologicalSpace (sheafH A hu U 1) := via (toSheafOne A hu c)

def sheafOne : let _ := oneTopology A hu c; sheafH A hu U 1 ≃L[ℂ] Coker (c hu) :=
  let _ := oneTopology A hu c
  (viaIso (toSheafOne A hu c)).symm.trans (oneIso A c hu)

theorem quotient_cochains :
    let _ := oneTopology A hu c
    IsQuotientMap (representOne A hu c) := by
  let _ := oneTopology A hu c
  have d := (viaIso (toSheafOne A hu c)).toHomeomorph.isQuotientMap.comp
    (differential A (c hu)).range.isQuotientMap_mkQ
  have e : (viaIso (toSheafOne A hu c)).toHomeomorph ∘
      (differential A (c hu)).range.mkQ = representOne A hu c :=
    funext (toSheafOne_apply A hu c)
  rwa [e] at d

theorem sheafOne_apply (g : E1 A U) :
    let _ := oneTopology A hu c
    sheafOne A hu c (representOne A hu c g) = proj (c hu)
      (bandMean A.pos A.seam g.2 - bandMean A.mpos A.middle g.1) :=
  firstCohomology_apply A hu c g

theorem sheafOne_seam (f : Space U) :
    let _ := oneTopology A hu c
    (sheafOne A hu c).symm (proj (c hu) f) = representOne A hu c (0,embed A.l A.h f) :=
  toSheafOne_apply A hu c _

theorem sheaf_dichotomy {θ : ℝ} (h : Irrational θ) :
    let _ := oneTopology A (phase_norm θ) circular_star
    let L := sheafH A (phase_norm θ) starPlane 1
    (Bound (phase θ) → Nonempty (L ≃L[ℂ] ℂ) ∧ Module.finrank ℂ L = 1) ∧
    (¬ Bound (phase θ) → ¬ T2Space L ∧ ¬ FiniteDimensional ℂ L) := by
  let _ := oneTopology A (phase_norm θ) circular_star
  let e := viaIso (toSheafOne A (phase_norm θ) circular_star)
  obtain ⟨i,j⟩ := one_dichotomy A h
  constructor
  · intro p
    obtain ⟨⟨b⟩,l⟩ := i p
    exact ⟨⟨e.symm.trans b⟩,e.symm.toLinearEquiv.finrank_eq.trans l⟩
  intro d
  obtain ⟨m,n⟩ := j d
  exact ⟨fun _ => m e.toHomeomorph.isEmbedding.t2Space,fun _ =>
    n (Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.injective)⟩

end ANNS.ChapterIII.Kazama.Suspension
