module

public import Oka.RegularAlgebra
public import Oka.Hadamard

/-! Analytic projections that set a list of coordinates to zero, and their action on analytic germs. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Oka Oka.HolGerm Oka.Cartan RingTheory.Sequence
variable {I : Type} [Fintype I] {i j : I} {l : List I}

abbrev Space (I : Type) := I → ℂ
abbrev GermRing (I : Type) [Fintype I] := HolGerm (Space I)

def project (l : List I) (z : Space I) : Space I := fun i => if i ∈ l then 0 else z i

omit [Fintype I] in
theorem project_zero (l : List I) : project l 0 = 0 := by
  ext i
  simp [project]

theorem analytic_coord (i : I) (z : Space I) :
    AnalyticAt ℂ (fun x : Space I => x i) z :=
  (ContinuousLinearMap.proj i : Space I →L[ℂ] ℂ).analyticAt z

theorem project_hol (l : List I) (z : Space I) : AnalyticAt ℂ (project l) z := by
  let L : Space I →L[ℂ] Space I := ContinuousLinearMap.pi fun i =>
    if i ∈ l then 0 else ContinuousLinearMap.proj i
  have he : project l = ⇑L := by
    funext x i
    by_cases h : i ∈ l <;> simp [project,L,h]
  rw [he]
  exact L.analyticAt _

omit [Fintype I] in
theorem project_cons (i : I) (l : List I) (z : Space I) :
    project [i] (project l z) = project (i :: l) z := by
  ext j
  by_cases e : j = i <;> simp [project,e]

theorem project_tendsto (l : List I) :
    Tendsto (project l) (𝓝 (0 : Space I)) (𝓝 0) := by
  simpa only [ContinuousAt,project_zero] using (project_hol l 0).continuousAt

def evaluate (l : List I) : GermRing I →+* GermRing I where
  toFun a := ⟨a.val.compTendsto (project l) (project_tendsto l), by
    obtain ⟨f,hf,e⟩ := a.property
    refine ⟨f ∘ project l,hf.comp_of_eq (project_hol l 0) (project_zero l),?_⟩
    rw [← e]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨f,hf,e⟩ := a.property
    obtain ⟨g,hg,h⟩ := b.property
    change (a.val + b.val).compTendsto (project l) (project_tendsto l) =
      a.val.compTendsto (project l) (project_tendsto l) +
      b.val.compTendsto (project l) (project_tendsto l)
    rw [← e,← h]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨f,hf,e⟩ := a.property
    obtain ⟨g,hg,h⟩ := b.property
    change (a.val * b.val).compTendsto (project l) (project_tendsto l) =
      a.val.compTendsto (project l) (project_tendsto l) *
      b.val.compTendsto (project l) (project_tendsto l)
    rw [← e,← h]
    rfl
end Oka.Grauert.Coordinate
