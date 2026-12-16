module

public import ANNS.ChapterII.CechLimitBounded
public import ANNS.ChapterII.CechSectionFineTopology

/-! # ANNS II.3.118. An increasing exhaustion by finite-dimensional images gives a strict LF presentation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Set Function
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]


theorem fine_embedding {F : Type u} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (f : E →ₗ[ℂ] F) (h : Injective f) :
    letI := FineTopology.structureOn E
    letI := FineTopology.structureOn F
    IsClosedEmbedding f := by
  let := FineTopology.structureOn E
  let := FineTopology.structureOn F
  obtain ⟨hg,ht,_,_,hp⟩ := FineTopology.frechet E
  obtain ⟨hg',ht',_,_,hp'⟩ := FineTopology.frechet F
  exact LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr h)

variable [TopologicalSpace E] [PolynormableSpace ℂ E]

/-- Use images as stages. The source maps that produced them need not be injective. -/
def of_images (V : ℕ → Submodule ℂ E) (hV : Monotone V)
    (hfinite : ∀ i, FiniteDimensional ℂ (V i))
    (hc : ∀ x, ∃ i, x ∈ V i)
    (hfin : ∀ {B : Type u} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
      [PolynormableSpace ℂ B] (f : E →ₗ[ℂ] B), Continuous f) :
    StrictPresentation E where
  stage i := V i
  groups _ := inferInstance
  modules _ := inferInstance
  structures i := FineTopology.structureOn (V i)
  frechet i := FineTopology.frechet (V i)
  step i := Submodule.inclusion (hV (Nat.le_succ i))
  strict i := fine_embedding _ (Submodule.inclusion_injective _)
  embed i := (V i).subtype
  injective _ := Subtype.val_injective
  compatible _ _ := rfl
  exhausts x := by obtain ⟨i,h⟩ := hc x; exact ⟨i,⟨x,h⟩,rfl⟩
  continuous i := FineTopology.continuous _ _
  final f := ⟨fun _ i ↦ FineTopology.continuous _ _,fun _ ↦ hfin f⟩

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
