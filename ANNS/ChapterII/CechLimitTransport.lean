module

public import ANNS.ChapterII.CechLimitLegs

/-! # ANNS II.3.118. Transport a strict LF presentation through a continuous linear equivalence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures


variable {F : Type u} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [PolynormableSpace ℂ F] (e : E ≃L[ℂ] F)

def transport : StrictPresentation F where
  stage := P.stage
  groups := P.groups
  modules := P.modules
  structures := P.structures
  frechet := P.frechet
  step := P.step
  strict := P.strict
  embed i := e.toLinearEquiv.toLinearMap.comp (P.embed i)
  injective i := e.injective.comp (P.injective i)
  compatible i x := congrArg e (P.compatible i x)
  exhausts x := by
    obtain ⟨i,a,ha⟩ := P.exhausts (e.symm x)
    exact ⟨i,a,(congrArg e ha).trans (e.apply_symm_apply x)⟩
  continuous i := e.continuous.comp (P.continuous i)
  final f := by
    refine ⟨fun h i ↦ h.comp (e.continuous.comp (P.continuous i)),fun h ↦ ?_⟩
    have ht := (P.final (f.comp e.toLinearEquiv.toLinearMap)).mpr h
    exact (ht.comp e.symm.continuous).congr (fun x ↦ congrArg f (e.apply_symm_apply x))

theorem transport_embed (i : ℕ) (x : P.stage i) :
    (P.transport e).embed i x = e (P.embed i x) := rfl

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
