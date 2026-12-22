module

public import ANNS.ChapterIII.KodairaPatch

/-! # ANNS III.2.136. Interpolation over an arbitrary finite set of distinct points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules HolBundle DefiningIdeal
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true

variable {S : RingedSpace.{0}} {M N : Modules.Mod S} {U T : Opens S}


attribute [local instance] ANNS.ChapterII.sections_additive


variable {B : LocRingSpC} (J : DefiningIdeal B) (L : Modules.Mod B.space.toRingedSpace)
    {ι : Type}


variable [T1Space B.space] [Finite ι] (x : ι → B.space) (hi : Function.Injective x)
    (V : ι → Opens B.space) (hx : ∀ i,x i ∈ V i)

def avoid (i : ι) : Opens B.space :=
  ⟨(x '' {j | j ≠ i})ᶜ, (Set.toFinite _).image x |>.isClosed |>.isOpen_compl⟩

def cover : Option ι → Opens B.space
  | none => ⟨(Set.range x)ᶜ,(Set.finite_range x).isClosed.isOpen_compl⟩
  | some i => V i ⊓ avoid x i

include hi hx in
theorem cover_self (i : ι) : x i ∈ cover x V (some i) :=
  ⟨hx i,fun ⟨_,hj,e⟩ => hj (hi e)⟩

theorem cover_unique (i : Option ι) (j : ι) (h : x j ∈ cover x V i) : i = some j := by
  cases i with
  | none => exact (h ⟨j,rfl⟩).elim
  | some i => exact congrArg some (by_contra fun h' => h.2 ⟨j,Ne.symm h',rfl⟩)

include hi hx in
theorem interpolate (hs : J.support ⊆ Set.range x)
    (hf : Modules.Flat L) (h₁ : H1Zero (J.tensorWith L)) (w : ∀ i,sec L (V i)) :
    ∃ t : sec L ⊤, ∀ i,∃ (W : Opens B.space) (k : W ≤ V i),x i ∈ W ∧
      ∃ u : sec (J.tensorWith L) W,
        (J.multiply L).val.app (op W) u = resM le_top t - resM k (w i) := by
  have hc : ⊤ ≤ iSup (cover x V) := by
    intro y _
    apply Opens.mem_iSup.mpr
    by_cases e : y ∈ Set.range x
    · obtain ⟨j,rfl⟩ := e
      exact ⟨some j,cover_self x hi V hx j⟩
    exact ⟨none,e⟩
  have ho : ∀ i j, i ≠ j → ∀ y ∈ (cover x V i ⊓ cover x V j : Opens B.space),
      y ∉ J.support := by
    intro i j ne y hy h
    obtain ⟨k,rfl⟩ := hs h
    exact ne ((cover_unique x V i k hy.1).trans (cover_unique x V j k hy.2).symm)
  let a : ∀ i,sec L (cover x V i)
    | none => 0
    | some i => resM inf_le_left (w i)
  obtain ⟨t,ht⟩ := patch_sections J L (cover x V) hc ho a hf h₁
  exact ⟨t,fun i => ⟨cover x V (some i),inf_le_left,cover_self x hi V hx i,ht (some i)⟩⟩

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
