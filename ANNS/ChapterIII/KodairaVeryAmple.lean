module

public import ANNS.ChapterIII.KodairaTarget

/-! # ANNS III.2.136. Projective embeddings from the complete linear system in every basis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

variable {L}

theorem empty_of_zero (h : Interpolates L) {σ : H 0 →ₗ[ℂ] Global L} (hs : Surjective σ) :
    IsEmpty X := by
  constructor
  intro z
  obtain ⟨i,hi⟩ := L.data.cover z
  let e := L.data.localFrame i
  obtain ⟨t,ht⟩ := value_surj h e hi 1
  obtain ⟨v,hv⟩ := hs (L.data.fromSheaf ⊤ t)
  rw [value_eq,← eval_section,← hv,Subsingleton.elim v 0,map_zero,map_zero] at ht
  exact zero_ne_one ht

theorem empty_system [IsEmpty X] (σ : H n →ₗ[ℂ] Global L) :
    ∃ F : X → ℙ ℂ (H n), Realizes σ F := by
  let F : X → ℙ ℂ (H n) := isEmptyElim
  have he : A.Embedding (projective n) F := by
    refine ⟨fun x => isEmptyElim x,?_⟩
    exact (continuous_of_discreteTopology (f := F)).isClosedEmbedding
      (fun {x} => isEmptyElim x) |>.isEmbedding
  refine ⟨F,fun {_} _ x => isEmptyElim x,he,⟨?_⟩⟩
  exact ⟨fun x => isEmptyElim x,fun z => isEmptyElim z.proj⟩

theorem embedding_of_interpolation [CompactSpace X] (h : Interpolates L)
    (σ : H n →ₗ[ℂ] Global L) (hs : Surjective σ) :
    ∃ F : X → ℙ ℂ (H n), Realizes σ F := by
  cases n with
  | zero =>
    let _ := empty_of_zero h hs
    exact empty_system σ
  | succ n =>
    obtain ⟨F,hF⟩ := exists_map σ (generates_of_onto σ h hs)
    exact ⟨F,bySections_iff.mpr hF,hF.embedding h hs,⟨hF.pullbackIso⟩⟩

def VeryAmple (L : HolBundle.Object A 1) : Prop :=
  FiniteDimensional ℂ (Global L) ∧
    ∀ {k : ℕ} (b : H k ≃ₗ[ℂ] Global L),∃ F : X → ℙ ℂ (H k), Realizes b.toLinearMap F

theorem VeryAmple.exists_basis (h : VeryAmple L) :
    ∃ b : H (Module.finrank ℂ (Global L)) ≃ₗ[ℂ] Global L,
      ∃ F : X → ℙ ℂ (H (Module.finrank ℂ (Global L))),Realizes b.toLinearMap F := by
  let _ := h.1
  let b := (Module.finBasis ℂ (Global L)).equivFun.symm
  exact ⟨b,h.2 b⟩

theorem veryAmple_of_interpolation [T2Space X] [CompactSpace X] (h : Interpolates L) :
    VeryAmple L :=
  ⟨finite_global L,fun b => embedding_of_interpolation h b.toLinearMap b.surjective⟩

theorem kodaira_forward [T2Space X] [CompactSpace X] (L : HolBundle.Object A 1)
    (h : L.data.Metric) (hp : h.IsPositive) :
    ∃ m₀ : ℕ,∀ m ≥ m₀,VeryAmple (HolBundle.Line.power L m) := by
  obtain ⟨k,hk⟩ := formula_191 L h hp
  exact ⟨k,fun m hm => veryAmple_of_interpolation (hk m hm)⟩

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
