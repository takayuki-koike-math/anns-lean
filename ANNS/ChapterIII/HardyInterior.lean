module

public import ANNS.ChapterIII.HardySlices

/-! # ANNS III.1.27. Continuous interior evaluation for the norm (113) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} {U : Set E} {r ρ : ℝ} {f g : E × W ι → ℂ}

variable [Nonempty ι] [CompactSpace ↥K] {hr : 0 < r}

theorem ofAnalytic_bound (hf : RegularOn K r f)
    (hρ : 0 ≤ ρ) (hρr : ρ < r) {x : E} (hx : x ∈ K) {w : W ι} (hw : ‖w‖ ≤ ρ) :
    ‖f (x,w)‖ ≤ Real.sqrt (evalBoundSq ι r ρ) * ‖ofAnalytic hr hf‖ := by
  have h := formula_130 hρ hρr (slice_regular hf hx) hw
  rw [← trace_sq hr.le (slice_regular hf hx),Real.sqrt_sq (norm_nonneg _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((slices hr hf).norm_coe_le_norm ⟨x,hx⟩)
    (Real.sqrt_nonneg _))

theorem ofAnalytic_unique (hf : RegularOn K r f) (hg : RegularOn K r g)
    (he : ofAnalytic hr hf = ofAnalytic hr hg)
    {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) : f p = g p := by
  have hz : ofAnalytic hr (hf.sub hg) = 0 := by
    rw [← sub_eq_zero] at he
    refine Eq.trans ?_ he
    apply Subtype.ext
    ext x : 1
    exact map_sub (traceL r) (boundary hr.le (slice_regular hf x.property))
      (boundary hr.le (slice_regular hg x.property))
  have hv : ‖p.2‖ < r := by simpa [mem_ball] using hp.2
  have he' := ofAnalytic_bound (hr := hr) (hf.sub hg) (norm_nonneg _) hv hp.1 (le_refl _)
  rw [hz,norm_zero,mul_zero] at he'
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he' (norm_nonneg _)))

omit [Nonempty ι] [CompactSpace ↥K] in
theorem exists_rep (a : A K ι hr) :
    ∃ (f : E × W ι → ℂ) (hf : RegularOn K r f), ofAnalytic hr hf = a := by
  obtain ⟨f,hf,he⟩ := a.property
  exact ⟨f,hf,Subtype.ext he⟩

def representative (a : A K ι hr) := (exists_rep a).choose

omit [Nonempty ι] [CompactSpace ↥K] in
theorem representative_regular (a : A K ι hr) : RegularOn K r (representative a) :=
  (exists_rep a).choose_spec.choose

omit [Nonempty ι] [CompactSpace ↥K] in
theorem ofAnalytic_representative (a : A K ι hr) :
    ofAnalytic hr (representative_regular a) = a :=
  (exists_rep a).choose_spec.choose_spec

theorem representative_ofAnalytic (hr : 0 < r) (hf : RegularOn K r f)
    {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) : representative (ofAnalytic hr hf) p = f p :=
  ofAnalytic_unique _ hf (ofAnalytic_representative _) hp

theorem representative_bound (a : A K ι hr) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    {x : E} (hx : x ∈ K) {w : W ι} (hw : ‖w‖ ≤ ρ) :
    ‖representative a (x,w)‖ ≤ Real.sqrt (evalBoundSq ι r ρ) * ‖a‖ := by
  have h := ofAnalytic_bound (hr := hr) (representative_regular a) hρ hρr hx hw
  rwa [ofAnalytic_representative] at h

def evaluateAt {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) : A K ι hr →L[ℂ] ℂ :=
  let L : A K ι hr →ₗ[ℂ] ℂ := {
    toFun := fun a ↦ representative a p
    map_add' := by
      intro a b
      refine ofAnalytic_unique (hr := hr) (representative_regular (a+b))
        ((representative_regular a).add (representative_regular b)) ?_ hp
      rw [ofAnalytic_add hr (representative_regular a) (representative_regular b),ofAnalytic_representative,ofAnalytic_representative,
        ofAnalytic_representative]
    map_smul' := by
      intro c a
      refine ofAnalytic_unique (hr := hr) (representative_regular (c • a))
        (g := c • representative a) (fun x hx ↦ analyticAt_const.smul
          (representative_regular a x hx)) ?_ hp
      rw [ofAnalytic_smul hr c (representative_regular a),ofAnalytic_representative,ofAnalytic_representative] }
  L.mkContinuous (Real.sqrt (evalBoundSq ι r ‖p.2‖)) (fun a ↦
    representative_bound a (norm_nonneg _) (by simpa [mem_ball] using hp.2) hp.1 (le_refl _))

/-- Extend by zero only to regard this as a total family of functionals. -/
def ev (K : Set E) [CompactSpace ↥K] (ι : Type) [Fintype ι] [Nonempty ι] (hr : 0 < r)
    (p : E × W ι) : A K ι hr →L[ℂ] ℂ :=
  if h : p ∈ K ×ˢ ball 0 r then evaluateAt h else 0

theorem ev_eq (a : A K ι hr) {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) :
    ev K ι hr p a = representative a p := by rw [ev,dite_eq_left hp];rfl

theorem ev_ofAnalytic (hr : 0 < r) (hf : RegularOn K r f)
    {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) : ev K ι hr p (ofAnalytic hr hf) = f p :=
  (ev_eq _ hp).trans (representative_ofAnalytic hr hf hp)

theorem ev_bound (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (p : E × W ι) (hp : p ∈ K ×ˢ closedBall 0 ρ) (a : A K ι hr) :
    ‖ev K ι hr p a‖ ≤ Real.sqrt (evalBoundSq ι r ρ) * ‖a‖ := by
  rw [ev_eq a ⟨hp.1,closedBall_subset_ball hρr hp.2⟩]
  exact representative_bound a hρ hρr hp.1 (by simpa [mem_closedBall] using hp.2)

end ANNS.ChapterIII.Hardy
