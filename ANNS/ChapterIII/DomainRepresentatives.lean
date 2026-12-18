module

public import ANNS.ChapterIII.StalkConditions
public import ANNS.ChapterIII.ModelParameters
public import Oka.Nullstellensatz

/-! # ANNS III.2.37. Values and germs of a section in the coordinates of Oka's local theorem -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence

variable {A B : Set R.space} {D : Opens (H n)}

open Atlas Oka.AnalyticSheaf LocalCoordinates
open scoped HolStalk

variable (D : Opens (H n))

def representative (s : Sections (model D).space ⊤) : H n → ℂ :=
  functionOfSection D ⊤ ((domainSections D ⊤).symm s)

theorem representative_analytic (s : Sections (model D).space ⊤) (x : D) :
    AnalyticAt ℂ (representative D s) x.val :=
  functionOfSection_analytic D ⊤ _ x.val ⟨x,trivial,rfl⟩

theorem representative_value (s : Sections (model D).space ⊤) (x : D) :
    representative D s x.val = (model D).value (U := ⊤) ⟨x,trivial⟩ s := by
  let t := (domainSections D ⊤).symm s
  refine (functionOfSection_value D ⊤ t ⟨x,trivial⟩).trans ?_
  refine (Atlas.value (A := domain D) (W := ⊤) (domainSections D ⊤ t) ⟨x,trivial⟩).symm.trans ?_
  exact congrArg ((model D).value (U := ⊤) ⟨x,trivial⟩) ((domainSections D ⊤).apply_symm_apply s)

theorem representative_germ (s : Sections (model D).space ⊤) (x : D) :
    center x (globalGerm (model D) x s) =
      Oka.germAt (representative D s) x.val (representative_analytic D s x) := by
  let t := (domainSections D ⊤).symm s
  have he : s = domainSections D ⊤ t := ((domainSections D ⊤).apply_symm_apply _).symm
  calc
    _ = center x (globalGerm (model D) x (domainSections D ⊤ t)) := congrArg _ (congrArg _ he)
    _ = _ := by
      change Holomorphic.stalkEquiv x ((domainStalk x).symm
        ((model D).space.presheaf.germ ⊤ x trivial _)) = _
      rw [← domainStalk_germ,RingEquiv.symm_apply_apply,Holomorphic.stalkEquiv_germ]
      exact Holomorphic.sectionAt_apply _ _

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
