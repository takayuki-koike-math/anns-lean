module

public import ANNS.ChapterIII.AreaFormula

/-! # ANNS III.2.99. Finite linear combinations and reindexing of fiber integrals -/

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


namespace SumIntegral

variable {X Y Z ι : Type} [MeasurableSpace Y] {ν : Measure Y} {G P : Y → X → ℂ}
    {H : Y → Z → ℂ} {a b : ℂ}

theorem unique (hg : SumIntegral ν G a) (hp : SumIntegral ν G b) : a = b := by
  obtain ⟨g,_,h,rfl⟩ := hg
  obtain ⟨p,_,q,rfl⟩ := hp
  apply integral_congr_ae
  filter_upwards [h,q] with y hy hy'
  exact hy.unique hy'

theorem transfer (hg : SumIntegral ν G a)
    (hh : ∀ᵐ y ∂ν,∀ c,HasSum (G y) c → HasSum (H y) c) : SumIntegral ν H a := by
  obtain ⟨g,hi,h,rfl⟩ := hg
  refine ⟨_,hi,?_,rfl⟩
  filter_upwards [h,hh] with y hy hy'
  exact hy' _ hy

theorem congr (hg : SumIntegral ν G a) (he : G =ᵐ[ν] P) : SumIntegral ν P a :=
  hg.transfer (he.mono fun _ h _ e ↦ h ▸ e)

theorem zero (ν : Measure Y) : SumIntegral ν (fun _ (_ : X) ↦ 0) 0 :=
  ⟨0,integrable_zero _ _ _,Eventually.of_forall (fun _ ↦ hasSum_zero),integral_zero _ _⟩

theorem add (hg : SumIntegral ν G a) (hp : SumIntegral ν P b) :
    SumIntegral ν (fun y x ↦ G y x + P y x) (a+b) := by
  obtain ⟨g,hi,h,rfl⟩ := hg
  obtain ⟨p,hj,q,rfl⟩ := hp
  refine ⟨_,hi.add hj,?_,integral_add hi hj⟩
  filter_upwards [h,q] with y hy hy'
  exact hy.add hy'

theorem mul (hg : SumIntegral ν G a) (c : ℂ) :
    SumIntegral ν (fun y x ↦ c * G y x) (c*a) := by
  obtain ⟨g,hi,h,rfl⟩ := hg
  refine ⟨_,hi.const_mul c,?_,integral_const_mul _ _⟩
  exact h.mono fun _ hy ↦ hy.mul_left _

theorem sum {V : ι → Y → X → ℂ} {c : ι → ℂ} (u : Finset ι)
    (hi : ∀ i ∈ u,SumIntegral ν (V i) (c i)) :
    SumIntegral ν (fun y x ↦ ∑ i ∈ u,V i y x) (∑ i ∈ u,c i) := by
  induction u using Finset.induction with
  | empty => simpa using (zero (X := X) ν)
  | @insert i u h ih =>
    simp only [Finset.sum_insert h]
    exact (hi i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hi j (Finset.mem_insert_of_mem hj))

end SumIntegral

end ANNS.ChapterIII.Slicing
