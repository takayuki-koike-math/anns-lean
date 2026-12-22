module

public import ANNS.ChapterIII.CupChartExterior
public import ANNS.ChapterI.SmoothSimplexStokes
public import ANNS.ChapterI.SimplexExtensionIndependence
public import ANNS.ChapterI.SmoothSingularZeroIntegral

/-! # ANNS III.2, (202)–(203). Stokes for local forms on parametrized simplices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

abbrev ModelSpace (p : ℕ) := Fin p → ℝ

/-- The map has an extension smooth near the closed parameter simplex. -/
def Near {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (σ : ModelSpace p → M) (D : Set M) : Prop :=
  ∃ U : Set (ModelSpace p),IsOpen U ∧ simplex p ⊆ U ∧ ContDiffOn ℝ ∞ σ U ∧ MapsTo σ U D

variable {τ : ModelSpace p → H n}

theorem Near.maps (h : Near τ Ω) : MapsTo τ (simplex p) Ω := by
  obtain ⟨_,_,e,_,t⟩ := h
  exact t.mono_left e

theorem Near.at_point (h : Near τ Ω) {x : ModelSpace p} (hx : x ∈ simplex p) :
    ContDiffAt ℝ ∞ τ x := by
  obtain ⟨_,o,e,r,_⟩ := h
  exact r.contDiffAt (o.mem_nhds (e hx))

theorem Near.face {σ : ModelSpace (p+1) → H n}
    (h : Near σ Ω) (i : Fin (p+2)) : Near (σ ∘ face p i) Ω := by
  obtain ⟨U,o,e,r,t⟩ := h
  exact ⟨_,o.preimage (face_smooth p i).continuous,fun _ hx => e (face_mem p i hx),
    r.comp (face_smooth p i).contDiffOn (mapsTo_preimage _ _),t.comp (mapsTo_preimage _ _)⟩

def vectors (τ : ModelSpace p → H n) (x : ModelSpace p) (i : Fin p) : H n :=
  fderiv ℝ τ x (Pi.single i 1)

def localIntegral (τ : ModelSpace p → H n) (η : Local Ω) : ℂ :=
  ∫ x in simplex p,Frame.chartForm p η (τ x) (vectors τ x)

/-- The right hand side uses the ordered faces, including the oblique face. -/
theorem chart_stokes {σ : ModelSpace (p+1) → H n} (h : Near σ Ω) (η : Local Ω) :
    localIntegral σ (onForms Ω .hol η + onForms Ω .anti η) =
      ∑ i : Fin (p+2),(-1:ℤ)^i.val • localIntegral (σ ∘ face p i) η := by
  obtain ⟨U,o,e,r,t⟩ := h
  let a : SmoothSimplexCurrents.NearSimplex (H n) (p+1) := ⟨σ,U,o,e,r⟩
  let w := Frame.chartForm p η
  have H := SmoothSimplexCurrents.stokes_coordinate a w Ω.isOpen (Frame.chart_smooth η) t
  have hp := FormPullback.pullback_smooth σ w o r (Frame.chart_smooth η) t
  rw [coordinateBoundary_eq_oriented p _ hp.continuousOn e,orientedBoundaryIntegral_eq_faces] at H
  refine Eq.trans ?_ (Eq.trans H ?_)
  · apply setIntegral_congr_fun (simplex_isCompact _).measurableSet
    intro x hx
    dsimp only [a,w]
    rw [Frame.chartForm_d η (t (e hx))]
    rfl
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((-1:ℤ)^i.val • ·)
  unfold faceIntegral localIntegral
  apply setIntegral_congr_fun (simplex_isCompact p).measurableSet
  intro x hx
  change _ = Frame.chartForm p η (σ (face p i x))
    (fun j => fderiv ℝ (σ ∘ face p i) x (Pi.single j 1))
  rw [fderiv_comp x ((r.contDiffAt (o.mem_nhds (e (face_mem p i hx)))).differentiableAt
      (by simp)) ((face_smooth p i).differentiable (by simp) x)]
  rfl

end ANNS.ChapterIII.IntersectionCup
