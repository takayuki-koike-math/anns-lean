module

public import ANNS.ChapterIII.StrongExhaustionCore
public import ANNS.ChapterIII.ExhaustionPull
public import ANNS.ChapterIII.ExhaustionPatch
public import ANNS.ChapterIII.PshManifoldAgreement

/-! # ANNS III.2.150–151 and 185. Simultaneous local extensions and strong 1-convexity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1640000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Contraction (open_complex)
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Plurisubharmonic Plurisubharmonic.Space Potentials
open scoped Topology ContDiff
variable {U V : Opens R.space} {Z : Set R.space} {D : Set T.space}
variable (h : IsComplexSpace R) (k : IsComplexSpace T) {f : R ⟶ T}

theorem normalized_restriction {v : R.space → ℝ}
    (a : Profile V Z v) (b : CkPshOn (base h) ∞ v V)
    (s : CkStrictOn (base h) ∞ v ((V : Set R.space) \ Z)) :
    Normalized (open_complex h V) (Subtype.val ⁻¹' Z) (v ∘ Subtype.val) := by
  let := h.hausdorff
  refine ⟨fun x _ => open_restrict h V x (CkPshAt.split (b x.val x.property)).1,
    ?_,?_,open_exhausts a.levels,fun x => a.nonneg x.val x.property,fun x => a.zero x.val x.property⟩
  · exact fun x _ => open_restrict h V x
      (Extends.mono (b x.val x.property) (fun _ _ _ u => ⟨u.1.of_le (by simp),u.2⟩))
  · exact fun x hx => open_restrict h V x
      (Extends.mono (s x.val ⟨x.property,hx⟩) (fun _ _ _ u => ⟨u.1.of_le (by simp),u.2⟩))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

