module

public import ANNS.ChapterIII.SectionLocalCompact

/-! # III.2.166. Compactness can be checked on a finite family of target patches -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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

/-- The finite product step, also used for finite Čech cochains. -/
theorem compact_pi {ι A : Type} [Finite ι] [Zero A] [TopologicalSpace A]
    {E : ι → Type} [∀ i, TopologicalSpace (E i)] (f : A → ∀ i, E i)
    (h : ∀ i, IsCompactOperator (fun x ↦ f x i)) : IsCompactOperator f := by
  choose K hc hs using h
  refine ⟨_,isCompact_univ_pi hc,mem_of_superset (iInter_mem.mpr hs) ?_⟩
  intro x hx i _
  exact mem_iInter.mp hx i

namespace Cover

variable (D : Cover M U) (B : Cover M V)

theorem before (A : Presentation M W) (T : Presentation M V) (i : W ≤ U) (k : V ≤ W)
    (c : let _ := A.H.t; let _ := T.H.t; IsCompactOperator (rst M k)) :
    let _ := D.H.t
    let _ := T.H.t
    IsCompactOperator (rst M (k.trans i)) := by
  let _ := D.H.t
  let _ := A.H.t
  let _ := T.H.t
  have e : Continuous (rst M i) := by
    change @Continuous _ _ D.H.t A.H.t _
    rw [← A.singleton_top]
    exact D.continuous_res A.singleton i
  let f : Sec M U →L[ℂ] Sec M W := ⟨res M i,e⟩
  rw [show (rst M (k.trans i)) = rst M k ∘ f from funext fun x ↦ (rst_rst M k i x).symm]
  exact IsCompactOperator.comp_clm c f

theorem check_finite [Finite B.I] (i : V ≤ U)
    (c : ∀ j, let _ := D.H.t; let _ := (B.model j).H.t
      IsCompactOperator (rst M ((B.le j).trans i))) :
    let _ := D.H.t
    let _ := B.H.t
    IsCompactOperator (rst M i) := by
  let _ := D.H.t
  let _ := B.H.t
  let _ : ∀ j, TopologicalSpace (Sec M (B.A j)) := fun j ↦ (B.model j).H.t
  have e : Topology.IsClosedEmbedding B.view := ⟨B.embedding,B.closed_range⟩
  have u : IsCompactOperator (B.view ∘ rst M i) := by
    apply compact_pi
    intro j
    change IsCompactOperator (fun x ↦ rst M (B.le j) (rst M i x))
    simp only [rst_rst]
    exact c j
  obtain ⟨K,hK,h⟩ := u
  exact ⟨_,e.isCompact_preimage hK,h⟩

theorem after (C : Cover M W) (i : V ≤ U) (k : W ≤ V)
    (c : let _ := D.H.t; let _ := B.H.t; IsCompactOperator (rst M i)) :
    let _ := D.H.t
    let _ := C.H.t
    IsCompactOperator (rst M (k.trans i)) := by
  let _ := D.H.t
  let _ := B.H.t
  let _ := C.H.t
  let f : Sec M V →L[ℂ] Sec M W := ⟨res M k,B.continuous_res C k⟩
  rw [show (rst M (k.trans i)) = f ∘ rst M i from funext fun x ↦ (rst_rst M k i x).symm]
  exact IsCompactOperator.clm_comp c f

end Cover

end ANNS.ChapterIII.SectionTopology
