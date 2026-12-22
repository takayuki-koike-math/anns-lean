module

public import ANNS.ChapterIII.FrechetProjectionKernel

/-! # ANNS III.2.120. Closed graph argument for the projection in the smooth topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.FrechetHodge
open Topology Filter Set Function NonnegativeCohomology DolbeaultQuotient
open scoped InnerProductSpace Classical
set_option maxRecDepth 4096

variable (C : ComplexData) (q : ℕ)

variable (h : Regular C)

def projection : F C q →L[ℂ] F C q where
  toLinearMap := smoothProjection C q h
  cont := by
    let π := smoothProjection C q h
    apply ANNS.FrechetClosedGraph.continuous_of_graph_closed (π.restrictScalars ℝ)
    have he : ((π.restrictScalars ℝ).graph : Set (F C q × F C q)) =
        {t | j C q t.2 = project C q (j C q t.1)} := by
      ext t
      change t.2 = π t.1 ↔ _ = _
      rw [← smoothProjection_spec C q h]
      exact (C.stage q).injective.eq_iff.symm
    rw [he]
    exact isClosed_eq ((j C q).continuous.comp continuous_snd)
      ((project C q).continuous.comp ((j C q).continuous.comp continuous_fst))

def toCycles : F C q →L[ℂ] cycles (delta C.d) q :=
  (projection C q h).codRestrict _ (projected_cycle C q h)

def toCohomology : F C q →L[ℂ] Coho C q :=
  (quotient C.d C.dSq q).comp (toCycles C q h)

theorem toCohomology_cycle (u : cycles (delta C.d) q) :
    toCohomology C q h u = quotient C.d C.dSq q u :=
  congrArg (quotient C.d C.dSq q) (Subtype.ext (projection_fixed C q h (u := u.val) u.property))

end ANNS.ChapterIII.FrechetHodge
