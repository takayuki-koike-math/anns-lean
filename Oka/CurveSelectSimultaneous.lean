module

public import Oka.CurveSelectUpper

/-! For stratified data, arbitrarily many conditions that hold near a point separately hold on a common neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

variable {D I : Type} {J : X → D}

theorem common_near (a : Stratified X J) (P : I → D → Prop)
    (h : ∀ i, ∀ᶠ z in 𝓝 p, P i (J z)) :
    ∀ᶠ z in 𝓝 p, ∀ i, P i (J z) := by
  obtain ⟨B,c,e⟩ := exists_compact_mem_nhds p
  have d : ∀ᶠ z in 𝓝 p, ∀ w ∈ J '' B, J z = w → ∀ i, P i w := by
    refine (eventually_all_finite (a.finite c)).mpr ?_
    intro w _
    by_cases b : ∀ i, P i w
    · exact Eventually.of_forall fun _ _ => b
    obtain ⟨i,v⟩ := not_forall.mp b
    filter_upwards [h i] with z k r
    exact (v (r ▸ k)).elim
  filter_upwards [e,d] with z r l using l _ (mem_image_of_mem _ r) rfl

theorem near_increasing (a : Stratified X J) (P : D → Prop)
    (h : ∀ x, ∀ᶠ z in 𝓝 x, P (J z) → P (J x)) :
    AnalyticSubset X.A {x | P (J x)} := by
  apply (a.test P).closed
  apply isClosed_of_closure_subset
  intro x u
  obtain ⟨w,d,e⟩ := (((mem_closure_iff_frequently.mp u)).and_eventually (h x)).exists
  exact e d

theorem analytic_closure_at (P : D → Prop)
    (h : ∀ᶠ z in 𝓝 p, P (J z) → P (J p)) :
    p ∈ closure {x | P (J x)} ↔ P (J p) := by
  refine ⟨fun u => ?_,fun v => subset_closure v⟩
  obtain ⟨w,d,e⟩ := ((mem_closure_iff_frequently.mp u).and_eventually h).exists
  exact e d
end Oka.Grauert.AnalyticSpace.CurveSelection
