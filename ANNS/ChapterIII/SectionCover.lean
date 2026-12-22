module

public import ANNS.ChapterIII.SectionPresentation

/-! # III.2.166. Countable gluing of local Fréchet quotients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]

/-- A countable family of local quotient models. Empty opens and empty covers are allowed. -/
structure Cover (M : SheafOfModules.{0} X.R) (U : Opens X) where
  I : Type
  [count : Countable I]
  A : I → Opens X
  le : ∀ i, A i ≤ U
  covers : ∀ x ∈ U, ∃ i, x ∈ A i
  model : ∀ i, Presentation M (A i)

attribute [scoped instance] Cover.count

namespace Cover

variable (D : Cover M U)

abbrev E := ∀ i, Sec M (D.A i)

def view : Sec M U →ₗ[ℝ] D.E :=
  LinearMap.pi fun i ↦ (res M (D.le i)).restrictScalars ℝ

theorem view_apply (x : Sec M U) (i : D.I) :
    D.view x i = rst M (D.le i) x := rfl

theorem view_injective : Function.Injective D.view :=
  fun x y h ↦ local_eq M D.le D.covers x y (congrFun h)

theorem range_eq :
    Set.range D.view = ⋂ i : D.I, ⋂ j : D.I, {a : D.E |
      rst M (inf_le_left : D.A i ⊓ D.A j ≤ D.A i) (a i) =
      rst M (inf_le_right : D.A i ⊓ D.A j ≤ D.A j) (a j)} := by
  ext a
  simp only [mem_iInter,mem_ofPred_eq]
  constructor
  · rintro ⟨x,rfl⟩ i j
    rw [view_apply,view_apply,rst_rst,rst_rst]
  · intro h
    let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := (SheafOfModules.toSheaf X.R).obj M
    obtain ⟨x,hx⟩ := (F.existsUnique_gluing' D.A U (fun i ↦ homOfLE (D.le i))
      (fun x hx ↦ Opens.mem_iSup.mpr (D.covers x hx)) (fun i ↦ a i) (by intro i j; exact h i j)).exists
    exact ⟨x,funext hx⟩

theorem closed_range :
    let _ : ∀ i, TopologicalSpace (Sec M (D.A i)) := fun i ↦ (D.model i).H.t
    IsClosed (Set.range D.view) := by
  let _ : ∀ i, TopologicalSpace (Sec M (D.A i)) := fun i ↦ (D.model i).H.t
  rw [D.range_eq]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  have m : Continuous (fun a : D.E => (a i,a j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  have h : IsClosed {z : Sec M (D.A i) × Sec M (D.A j) |
      rst M (inf_le_left : D.A i ⊓ D.A j ≤ D.A i) z.1 =
      rst M (inf_le_right : D.A i ⊓ D.A j ≤ D.A j) z.2} :=
    (D.model i).closed_match (D.model j) inf_le_left inf_le_right
  exact h.preimage m

/-- The topology is induced by all projections to the local quotients. -/
def H : Frechet (Sec M U) := by
  let _ : ∀ i, MetricSpace (Sec M (D.A i)) := fun i ↦ (D.model i).H.space.metric
  let _ : ∀ i, IsUniformAddGroup (Sec M (D.A i)) := fun i ↦ by
    let _ := (D.model i).H.space.iso
    exact uniform_group
  let _ : ∀ i, ContinuousSMul ℝ (Sec M (D.A i)) := fun i ↦ (D.model i).H.smul
  let _ : ∀ i, LocallyConvexSpace ℝ (Sec M (D.A i)) := fun i ↦ (D.model i).H.convex
  let _ : ∀ i, SecondCountableTopology (Sec M (D.A i)) := fun i ↦ (D.model i).H.count
  let _ : ∀ i, CompleteSpace (Sec M (D.A i)) := fun i ↦ (D.model i).H.space.complete
  exact Frechet.induced D.view D.view_injective D.closed_range

theorem embedding :
    let _ : ∀ i, TopologicalSpace (Sec M (D.A i)) := fun i ↦ (D.model i).H.t
    let _ := D.H.t
    Topology.IsEmbedding D.view := by
  let _ : ∀ i, TopologicalSpace (Sec M (D.A i)) := fun i ↦ (D.model i).H.t
  let _ := D.H.t
  exact ⟨⟨rfl⟩,D.view_injective⟩

theorem project (i : D.I) :
    let _ := D.H.t
    let _ := (D.model i).H.t
    Continuous (rst M (D.le i)) := by
  let _ : ∀ j, TopologicalSpace (Sec M (D.A j)) := fun j ↦ (D.model j).H.t
  let _ := D.H.t
  exact (continuous_apply i).comp D.embedding.continuous

end Cover

end ANNS.ChapterIII.SectionTopology


