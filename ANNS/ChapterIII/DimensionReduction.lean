module

public import ANNS.ChapterIII.SpaceDimension

/-! # ANNS III.2.40. Formula (159) for the actual reduction and each analytic branch -/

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

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

def ofGerm (R : LocRingSpC) (x : R.space) (P : SetGerm R x) :=
  ringKrullDim (LocalRing R x ⧸ germIdeal R x P)

theorem germ_mono (x : R.space) : Monotone (ofGerm R x) :=
  fun _ _ e ↦ quotient_anti _ (germ_antitone _ e)

theorem germ_top_dim (h : IsComplexSpace R) (x : R.space) :
    ofGerm R x ⊤ = localDim R x := by
  rw [ofGerm,germ_top h]
  exact (quotient_nil _).symm

theorem closed_germ (A : Set R.space) (x : (vanishing R A).base) :
    localDim (vanishing R A).object x = ofGerm R x.val (setGerm R x.val A) :=
  (ringKrullDim_eq_of_ringEquiv ((vanishing R A).stalkQuotient x)).symm

theorem reduction_local (p : (Reduction.object R).space) :
    localDim (Reduction.object R) p = localDim R (Reduction.topology R p) :=
  (ringKrullDim_eq_of_ringEquiv (Reduction.localRing p)).symm.trans (quotient_nil _).symm

theorem reduction_dim (R : LocRingSpC) : dim (Reduction.object R) = dim R := by
  refine le_antisymm (closed_dim_le _) (iSup_le fun p ↦ ?_)
  obtain ⟨q,rfl⟩ := (Reduction.topology R).surjective p
  exact (reduction_local q).symm.le.trans (local_le _ _)

theorem component_max (h : IsComplexSpace R) (x : R.space) :
    IsGreatest (ofGerm R x '' {Q | Component R x ⊤ Q}) (localDim R x) := by
  have := h.noetherian x
  obtain ⟨p,e⟩ := (formula_159 (LocalRing R x)).2.1
  constructor
  · refine ⟨zeroGerm h p.val,?_,?_⟩
    · rw [local_branches h x]
      exact ⟨p.val,p.property,rfl⟩
    rw [ofGerm,theorem_2_37,p.property.1.1.radical]
    exact e
  rintro _ ⟨Q,_,rfl⟩
  exact ringKrullDim_quotient_le _

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
