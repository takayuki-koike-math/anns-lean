module

public import ANNS.ChapterII.CechSectionFineTopology
public import ANNS.ChapterII.GoodOpenFrame

/-! # ANNS II.3.118. Section spaces and finite-rank coefficients on a good family. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Scalars

open Topology
open scoped Classical
universe u
variable {X : TopCat.{u}} {ι κ : Type u} {Z : Set X} {F : AbSheaf X} {L : Opens X → Prop}
open TopologicalComparison
variable (v : Scalars F) {U : ι → Opens X}


def linear {D E : Opens X} (h : D ≤ E) :
    letI := v.modC D
    letI := v.modC E
    S F.obj E →ₗ[ℂ] S F.obj D :=
  letI := v.modC D
  letI := v.modC E
  { toAddHom := (res F.obj h).toAddHom
    map_smul' := v.smul h }

theorem cont {D E : Opens X} (h : D ≤ E) :
    letI := v.modC D
    letI := v.modC E
    letI := FineTopology.structureOn (S F.obj D)
    letI := FineTopology.structureOn (S F.obj E)
    Continuous (res F.obj h) := by
  let := v.modC D
  let := v.modC E
  let := FineTopology.structureOn (S F.obj D)
  have : PolynormableSpace ℂ (S F.obj D) := (FineTopology.defines _).toPolynormableSpace
  exact FineTopology.continuous _ (v.linear h)

@[instance_reducible]
def spaces : SectionSpaces F where
  modC := v.modC
  unif D := letI := v.modC D; FineTopology.structureOn (S F.obj D)
  group D := letI := v.modC D; FineTopology.group (S F.obj D)
  smul := v.smul
  cont := v.cont

def FiniteOnContractibles : Prop :=
  ∀ D : Opens X, ContractibleSpace D →
    letI := v.modC D
    FiniteDimensional ℂ (S F.obj D)

theorem finite (hf : v.FiniteOnContractibles) (hg : Good U)
    (n : ℕ) (t : Fin (n+1) → ι) :
    letI := v.spaces
    FiniteDimensional ℂ (S F.obj (meet U t)) := by
  let := v.spaces
  by_cases h : (meet U t : Set X).Nonempty
  · exact hf _ (hg.contractible_meet n t h)
  · have : Subsingleton (S F.obj (meet U t)) :=
      ⟨sections_empty F (meet U t) (fun ⟨x⟩ ↦ h ⟨x,x.property⟩)⟩
    exact FiniteDimensional.of_injective (0 : S F.obj (meet U t) →ₗ[ℂ] ℂ)
      (fun _ _ _ ↦ Subsingleton.elim _ _)

theorem frechet (hf : v.FiniteOnContractibles) (hg : Good U) :
    letI := v.spaces
    FrechetIntersections F U := by
  let := v.spaces
  intro n t
  have := v.finite hf hg n t
  exact FineTopology.frechet (S F.obj (meet U t))

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Scalars
