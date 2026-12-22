module

public import ANNS.ChapterIII.SectionFiniteCover

/-! # III.2.166. Compact restriction without a Stein or a reducedness assumption -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1220000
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

theorem compact_res (D : Cover M U) (B : Cover M V) (m : Coherent X.R M)
    (i : V ≤ U) (c : IsCompact (closure (V : Set X))) (k : closure (V : Set X) ⊆ U) :
    let _ := D.H.t
    let _ := B.H.t
    IsCompactOperator (rst M i) := by
  let K := closure (V : Set X)
  choose W L hW hL A T h using fun x : K ↦ compact_near m x.val (k x.property)
  obtain ⟨s,hs⟩ := c.elim_finite_subcover (fun x ↦ (L x : Set X)) (fun x ↦ (L x).isOpen)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,(h ⟨x,hx⟩).1⟩)
  let G : Opens X := ⨆ j : s, L j.val
  have a : G ≤ U := iSup_le fun j ↦ (hL j.val).trans (hW j.val)
  have b : V ≤ G := by
    intro x hx
    obtain ⟨y,hy,e⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact Opens.mem_iSup.mpr ⟨⟨y,hy⟩,e⟩
  let C : Cover M G := {
    I := s
    A := fun j ↦ L j.val
    le := fun j ↦ le_iSup (fun r : s ↦ L r.val) j
    covers := fun _ h ↦ Opens.mem_iSup.mp h
    model := fun j ↦ T j.val }
  let : Finite C.I := inferInstanceAs (Finite (↥s))
  apply D.after C B a b
  apply D.check_finite C a
  intro j
  exact D.before (A j.val) (T j.val) (hW j.val) (hL j.val) (h j.val).2

end Cover

end ANNS.ChapterIII.SectionTopology
