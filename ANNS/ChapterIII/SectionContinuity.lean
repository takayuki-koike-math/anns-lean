module

public import ANNS.ChapterIII.SectionCover

/-! # III.2.166. Independence of the patches, local models and generators by the closed graph theorem -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1490000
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

namespace Cover

variable (D : Cover M U) (B : Cover N V)

def transfer (v : M ⟶ N) (k : V ≤ U) : Sec M U →ₗ[ℂ] Sec N V :=
  (res N k).comp (transform v U)

theorem graph (v : M ⟶ N) (k : V ≤ U) :
    {p : Sec M U × Sec N V | transfer v k p.1 = p.2} =
      ⋂ i : D.I, ⋂ j : B.I, {p : Sec M U × Sec N V |
        rst N (inf_le_left : D.A i ⊓ B.A j ≤ D.A i)
          (action v (D.A i) (rst M (D.le i) p.1)) =
        rst N (inf_le_right : D.A i ⊓ B.A j ≤ B.A j) (rst N (B.le j) p.2)} := by
  ext p
  simp only [mem_iInter,mem_ofPred_eq,rst_rst]
  change rst N k (action v U p.1) = p.2 ↔ _
  constructor
  · intro h i j
    rw [← h,rst_rst]
    exact (congrArg (rst N (inf_le_left : D.A i ⊓ B.A j ≤ D.A i))
      (action_res v (D.le i) p.1)).trans (rst_rst N _ _ _)
  · intro h
    let A (t : D.I × B.I) := D.A t.1 ⊓ B.A t.2
    apply local_eq N (A := A) (fun t => inf_le_right.trans (B.le t.2))
    · intro x hx
      obtain ⟨i,hi⟩ := D.covers x (k hx)
      obtain ⟨j,hj⟩ := B.covers x hx
      exact ⟨(i,j),hi,hj⟩
    · intro t
      rw [rst_rst]
      exact ((congrArg (rst N (inf_le_left : D.A t.1 ⊓ B.A t.2 ≤ D.A t.1))
        (action_res v (D.le t.1) p.1)).trans (rst_rst N _ _ _)).symm.trans (h t.1 t.2)

theorem continuous_transfer (v : M ⟶ N) (k : V ≤ U) :
    let _ := D.H.t
    let _ := B.H.t
    Continuous (transfer v k) := by
  let _ := D.H.t
  let _ := B.H.t
  apply Space.closed_graph D.H.space B.H.space (transfer v k).toAddMonoidHom
  change IsClosed {p : Sec M U × Sec N V | transfer v k p.1 = p.2}
  rw [D.graph B v k]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  let _ := (D.model i).H.t
  let _ := (B.model j).H.t
  have h : IsClosed {z : Sec M (D.A i) × Sec N (B.A j) |
      rst N (inf_le_left : D.A i ⊓ B.A j ≤ D.A i) (action v (D.A i) z.1) =
      rst N (inf_le_right : D.A i ⊓ B.A j ≤ B.A j) z.2} :=
    (D.model i).closed_compatibility (B.model j) v inf_le_left inf_le_right
  exact h.preimage ((D.project i).prodMap (B.project j))

theorem continuous_res (B : Cover M V) (k : V ≤ U) :
    let _ := D.H.t
    let _ := B.H.t
    Continuous (rst M k) :=
  D.continuous_transfer B (𝟙 M) k

theorem continuous_action (B : Cover N U) (v : M ⟶ N) :
    let _ := D.H.t
    let _ := B.H.t
    Continuous (action v U) := by
  let _ := D.H.t
  let _ := B.H.t
  exact (D.continuous_transfer B v le_rfl).congr (fun _ ↦ rst_id N _)

/-- The two topologies are equal on the very same space of sections. -/
theorem independent (B : Cover M U) : D.H.t = B.H.t := by
  have h (D B : Cover M U) : D.H.t ≤ B.H.t := by
    have e : @Continuous (Sec M U) (Sec M U) D.H.t B.H.t id := by
      rw [show (id : Sec M U → Sec M U) = rst M le_rfl from funext fun x => (rst_id M x).symm]
      exact D.continuous_res B le_rfl
    exact (@continuous_id_iff_le (Sec M U) D.H.t B.H.t).mp e
  exact le_antisymm (h D B) (h B D)

end Cover

end ANNS.ChapterIII.SectionTopology


