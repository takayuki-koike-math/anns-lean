module

public import ANNS.ChapterII.CechLimitStages

/-! # ANNS II.3.118. Test real convex neighborhoods using complex balanced sets and the complex gauge. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures
variable [Module ℝ E] [IsScalarTower ℝ ℂ E]
attribute [local instance] reals scalarTower real_smul convex stage_group


variable {U : Set E}

/-- A real convex set may be replaced by its complex balanced core. -/
def disk (U : Set E) : Set E := {x | ∀ z : ℂ, ‖z‖ ≤ 1 → z • x ∈ U}

omit [TopologicalSpace E] [PolynormableSpace ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] in
theorem disk_subset : disk U ⊆ U := by
  intro x hx
  simpa using hx 1 norm_one.le

omit [TopologicalSpace E] [PolynormableSpace ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] in
theorem disk_balanced : Balanced ℂ (disk U) := by
  rintro c hc _ ⟨x,hx,rfl⟩ z hz
  rw [smul_smul]
  exact hx (z*c) (by rw [norm_mul]; nlinarith [norm_nonneg z])

omit [TopologicalSpace E] [PolynormableSpace ℂ E] in
theorem disk_convex (h : Convex ℝ U) : Convex ℝ (disk U) := by
  intro x hx y hy a b ha hb hab z hz
  rw [smul_add,smul_comm z a,smul_comm z b]
  exact h (hx z hz) (hy z hz) ha hb hab

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] in
theorem disk_nhds (i : ℕ) (h : P.embed i ⁻¹' U ∈ 𝓝 0) :
    P.embed i ⁻¹' disk U ∈ 𝓝 0 := by
  have := (P.frechet i).seminorms
  apply mem_of_superset (balancedCore_mem_nhds_zero (𝕜 := ℂ) h)
  intro x hx z hz
  rw [← map_smul]
  exact balancedCore_subset (P.embed i ⁻¹' U)
    ((balancedCore.balanced _ z hz) ⟨x,hx,rfl⟩)

theorem real_neighborhood (hc : Convex ℝ U)
    (h : ∀ i, P.embed i ⁻¹' U ∈ 𝓝 0) : U ∈ 𝓝 0 := by
  have hd := fun i ↦ P.disk_nhds i (h i)
  have ha : Absorbent ℝ (disk U) := by
    rw [absorbent_iff_inv_smul]
    intro x
    obtain ⟨i,y,rfl⟩ := P.exhausts x
    have h' : Absorbent ℝ (P.embed i ⁻¹' disk U) := absorbent_nhds_zero (hd i)
    filter_upwards [(absorbent_iff_inv_smul.mp h') y] with c he
    change c⁻¹ • P.realEmbed i y ∈ disk U
    rw [← map_smul]
    exact he
  let p := gaugeSeminorm disk_balanced (disk_convex hc) ha
  have hp : Continuous p := P.continuous_seminorm p (fun i ↦ by
    change Continuous (p.comp (P.embed i))
    have := (P.frechet i).seminorms
    apply Seminorm.continuous' (r := 1)
    apply mem_of_superset (hd i)
    intro x hx
    rw [Seminorm.mem_closedBall,sub_zero]
    exact gauge_le_one_of_mem hx)
  apply mem_of_superset (Seminorm.ball_mem_nhds hp zero_lt_one)
  intro x hx
  exact disk_subset (setOfPred_gauge_lt_one_subset_self (disk_convex hc) ha.zero_mem ha
    ((Seminorm.mem_ball_zero p).mp hx))

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
