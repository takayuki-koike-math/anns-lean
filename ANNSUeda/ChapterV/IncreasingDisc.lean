module

public import ANNSUeda.ChapterV.PositiveJet

/-! # ANNS V.4.6(ii). A holomorphic disc in the strict superlevel set except at its center. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Hypersurface ANNS.ChapterIII.Jet
open scoped Laplacian
namespace Arc
variable {F : H 2 → ℝ} {p v w : H 2}

open ANNS.ChapterIII.Plurisubharmonic.Plane

/-- The boundary step in V.4.6 does not require that the prescribed
level be a regular value. The ambient complex dimension here is two. -/
theorem increasing (h : ContDiffAt ℝ 2 F p) (hs : ∀ v : H 2, v ≠ 0 → 0 < trace F p v) :
    ∃ g : ℂ → H 2, ContDiff ℂ ∞ g ∧ g 0 = p ∧
      ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → F p < F (g z) := by
  obtain ⟨v,w,hv,hL,hQ⟩ := choose_jet (del F p) (purePart (B F p))
  refine ⟨path p v w,path_smooth p v w,path_zero p v w,?_⟩
  have hp : ContDiffAt ℝ 2 (F ∘ path p v w) 0 :=
    (show ContDiffAt ℝ 2 F (path p v w 0) from by rwa [path_zero]).comp 0 (path_real p v w)
  have ht := hs v hv
  filter_upwards [quadratic_estimate hp (show 0 < trace F p v / 8 by positivity)] with z hz hn
  rw [Function.comp_apply,sub_zero,polynomial_formula h hL hQ] at hz
  have hl := (abs_le.mp hz).1
  nlinarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) ht]

theorem trace_eq (h : ContDiffAt ℝ 2 F p) (v : H 2) :
    trace F p v = Δ (F ∘ Plurisubharmonic.line p v) 0 := by
  have h0 : ContDiffAt ℝ 2 F (Plurisubharmonic.line p v 0) := by
    rwa [Plurisubharmonic.line_zero]
  rw [Plurisubharmonic.lap_line h0, Plurisubharmonic.line_zero]
  rfl

/-- Bridge from the chart model C × C to the coordinates of Chapter III. -/
def pair : H 2 ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.finTwoArrow ℂ ℂ

theorem pair_line (p v : H 2) (z : ℂ) :
    pair (Plurisubharmonic.line p v z) = pair p + z • pair v := by
  simp only [Plurisubharmonic.line,map_add,map_smul]

end Arc

end
end ANNS.ChapterV
