module

public import ANNS.ChapterIII.PluriharmonicUniqueness
public import ANNS.ChapterIII.PluriharmonicSmooth

/-! # ANNS III.2.78. Global exactness of the closed (1,0)-form in all charts and holomorphic splitting. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Metric

/-- The equation dg = ∂f holds in every compatible chart with one common primitive. -/
def HasPrimitive (A : Atlas X) (f g : X → ℂ) (U : Set X) : Prop :=
  ∀ a : Chart X, A.Admits a →
    Primitive (coordsOn a U) (f ∘ a.e.symm) (g ∘ a.e.symm)

def Exact (A : Atlas X) (f : X → ℂ) (U : Set X) : Prop :=
  ∃ g, A.HasPrimitive f g U

theorem PluriharmonicOn.closed (h : A.PluriharmonicOn f U) (ha : A.Admits a)
    {z : H a.dim} (hz : z ∈ coordsOn a U) : Closed (f ∘ a.e.symm) z :=
  (pluri_chart_on ha h z hz).closed

theorem HasPrimitive.good (h : A.HasPrimitive f g U) (ho : IsOpen U) (hx : x ∈ U) :
    A.Good g x :=
  (h _ (A.admits_chart x)).analytic (open_coords _ ho) _ (mem_coords (A.mem x) hx)

theorem HasPrimitive.splits (h : A.HasPrimitive f g U)
    (ho : IsOpen U) (hf : A.PluriharmonicOn f U) : A.SplitOn f U := by
  refine ⟨g,f-g,fun _ hx ↦ h.good ho hx,?_,?_⟩
  · intro x hx
    have ha := A.admits_chart x
    exact (h _ ha).remainder (open_coords _ ho)
      (fun z hz ↦ (pluri_chart_on ha hf z hz).1.differentiableAt (by simp))
      _ (mem_coords (A.mem x) hx)
  intro y _
  simp

theorem SplitOn.exact (h : A.SplitOn f U) (ho : IsOpen U) : A.Exact f U := by
  obtain ⟨g,k,hg,hk,he⟩ := h
  refine ⟨g,fun a ha z hz ↦ ?_⟩
  apply sum_derivative (good_coords ha hg _ hz) (h := k ∘ a.e.symm)
  · exact good_coords ha (f := fun y ↦ conj (k y)) hk _ hz
  filter_upwards [(open_coords a ho).mem_nhds hz] with y hy
  exact he hy.2

theorem exact_iff_split (ho : IsOpen U) (hf : A.PluriharmonicOn f U) :
    A.Exact f U ↔ A.SplitOn f U :=
  ⟨by rintro ⟨_,h⟩; exact h.splits ho hf,fun h ↦ h.exact ho⟩

theorem AsRealPart.half {u : X → ℝ} (ho : IsOpen U) (hg : ∀ x ∈ U, A.Good g x)
    (he : ∀ x ∈ U, u x = (g x).re) :
    A.HasPrimitive (fun y ↦ (u y : ℂ)) ((2:ℂ)⁻¹ • g) U := by
  intro a ha
  exact half_primitive (u := u ∘ a.e.symm) (open_coords a ho) (good_coords ha hg)
    (fun z hz ↦ he _ hz.2)

theorem exercise_2_78_i (ho : IsOpen U) {u : X → ℝ}
    (hf : A.PluriharmonicOn (fun y ↦ (u y : ℂ)) U) :
    A.AsRealPart u U ↔ A.Exact (fun y ↦ (u y : ℂ)) U := by
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨_,AsRealPart.half ho hg he⟩
  intro h
  exact ((exact_iff_split ho hf).mp h).real

end Atlas

end ANNS.ChapterIII.ComplexGeometry
