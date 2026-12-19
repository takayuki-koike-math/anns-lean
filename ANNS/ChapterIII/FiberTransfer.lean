module

public import ANNS.ChapterIII.SumIntegral

/-! # ANNS III.2.99. Passing from coordinates to intrinsic fibers, including zero weights -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : Set E} {F : E → E} {v : E → ℂ}


variable {X Y Z : Type} [MeasurableSpace Y] {ν : Measure Y} {U : Set X} {V : Set Z}
  {π : X → Y} {ρ : Z → Y} {w : X → ℂ} {u : Z → ℂ} {c : ℂ}

def row (U : Set X) (π : X → Y) (w : X → ℂ) (y : Y) (x : X) : ℂ :=
  if x ∈ U ∧ π x = y then w x else 0

omit [MeasurableSpace Y] in
theorem row_mem {x : X} {y : Y} (h : row U π w y x ≠ 0) :
    x ∈ U ∧ π x = y ∧ w x ≠ 0 := by
  unfold row at h
  split at h
  next e => exact ⟨e.1,e.2,h⟩
  exact False.elim (h rfl)

theorem reindex (h : SumIntegral ν (row U π w) c)
    (e : X → Z) (he : InjOn e U) (ho : MapsTo e U V)
    (hp : EqOn (ρ ∘ e) π U) (hw : EqOn (u ∘ e) w U)
    (hr : ∀ z ∈ V,u z ≠ 0 → z ∈ e '' U) : SumIntegral ν (row V ρ u) c := by
  apply h.transfer
  apply Eventually.of_forall
  intro y d hy
  apply (hasSum_iff_hasSum_of_ne_zero_bij (f := row V ρ u y) (g := row U π w y)
    (fun x ↦ e x.val) ?_ ?_ ?_).mpr hy
  · exact fun x z h ↦ Subtype.ext (he (row_mem x.property).1 (row_mem z.property).1 h)
  · intro z hz
    obtain ⟨hv,hρ,hu⟩ := row_mem hz
    obtain ⟨x,hx,rfl⟩ := hr z hv hu
    have hπ := (hp hx).symm.trans hρ
    refine ⟨⟨x,show row U π w y x ≠ 0 from ?_⟩,rfl⟩
    rw [row,ite_eq_left (And.intro hx hπ),← hw hx]
    exact hu
  · intro x
    obtain ⟨hx,hπ,_⟩ := row_mem x.property
    have hρ : ρ (e x.val) = y := (hp hx).trans hπ
    rw [row,row,ite_eq_left (And.intro (ho hx) hρ),ite_eq_left (And.intro hx hπ)]
    exact hw hx

theorem row_sum {ι : Type} {v : ι → X → ℂ} {a : ι → ℂ} (m : Finset ι)
    (hi : ∀ i ∈ m,SumIntegral ν (row U π (v i)) (a i))
    (hs : ∀ x ∈ U, ∑ i ∈ m,v i x = w x) :
    SumIntegral ν (row U π w) (∑ i ∈ m,a i) := by
  apply (SumIntegral.sum m hi).congr
  apply Eventually.of_forall
  intro y
  funext x
  unfold row
  by_cases h : x ∈ U ∧ π x = y
  · simp only [ite_eq_left h,hs x h.1]
  simp [h]

end ANNS.ChapterIII.Slicing
