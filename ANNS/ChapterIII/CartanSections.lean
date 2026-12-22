module

public import ANNS.ChapterIII.CoherentDefinition
public import Oka.ThickeningA

/-! # ANNS III.2.162, III.2.165. Global generation of the ANNS module stalks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan

open Coherence ANNS.ChapterII
open Set
open Oka.Transfer (rst)
variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
variable {U : Opens X} {M : SheafOfModules.{0} R} {A : Oka.Stein.Functions X}

/-- A neighbourhood of each compact set can use the same finite tuple of global sections. -/
def CompactGeneration (M : SheafOfModules.{0} R) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ (r : ℕ) (s : Fin r → Sec M ⊤) (U : Opens X),
    K ⊆ U ∧ Spans M (fun j ↦ rst M (le_top (a := U)) (s j))

/-- Theorem A, expressed directly in the modules and germs of II.3.58 and III.1.36. -/
def GlobalGeneration (M : SheafOfModules.{0} R) : Prop :=
  ∀ x : X, ∃ (r : ℕ) (s : Fin r → Sec M ⊤),
    Submodule.span (ringAt R x) (Set.range fun j ↦ germ M (x := x) (U := ⊤) trivial (s j)) = ⊤

theorem spans_of_generates {I : Type} [Fintype I] {s : I → Sec M U}
    (h : Oka.Stein.Thickening.Generates M s) : Spans M s := by
  apply (spans_iff_local s).mpr
  intro W i t x hx
  obtain ⟨V,j,hv,c,e⟩ := h.expand i t x hx
  exact ⟨V,j,j.trans i,hv,c,e⟩

theorem CompactGeneration.point (h : CompactGeneration M) : GlobalGeneration M := by
  intro x
  obtain ⟨r,s,U,k,g⟩ := h {x} isCompact_singleton
  refine ⟨r,s,?_⟩
  simpa only [germ_res] using g x (k (mem_singleton _))

theorem compact_generation [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (T : Oka.Stein.Thickening R A) (a : Oka.Stein.IsStein A) (h : Coherent M) :
    CompactGeneration M := by
  intro K hk
  obtain ⟨I,u,s,U,k,g⟩ := T.compact_theoremA a ((coherent_iff_oka M).mp h) hk
  let e := (Fintype.equivFin I).symm
  refine ⟨_,s ∘ e,U,k,fun x hx ↦ ?_⟩
  have b := spans_of_generates g x hx
  have r : Set.range (fun j ↦ germ M hx (rst M le_top ((s ∘ e) j))) =
      Set.range (fun i ↦ germ M hx (rst M le_top (s i))) :=
    e.surjective.range_comp (fun i ↦ germ M hx (rst M le_top (s i)))
  rw [r]
  exact b

end ANNS.ChapterIII.Cartan

