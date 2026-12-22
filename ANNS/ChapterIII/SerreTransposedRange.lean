module

public import ANNS.ChapterIII.SerreTranspose

/-! # ANNS III.2.132. Injectivity is the full transpose range condition -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology Function Set

variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, TopologicalSpace (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)
    (j : ℕ)

local instance transposedRangeAddCommGroup : AddCommGroup (closedDual D h j) := (closedDual D h j).addCommGroup
local instance transposedRangeModule : Module ℂ (closedDual D h j) := (closedDual D h j).module


/-- The range condition in (v), with a continuous current in the annihilator. -/
def ExactTranspose : Prop :=
  ∀ T : StrongDual ℂ (F j), (∀ x : cycles (delta D) j, T x.val = 0) →
    ∃ U : StrongDual ℂ (F (j+1)), ∀ x, U (D j x) = T x

theorem duality_injective_iff :
    Injective (duality D h j) ↔ ExactTranspose D j := by
  constructor
  · intro hi T hT
    let z : closedDual D h j := ⟨T,fun x _ ↦ hT x⟩
    have hz : (Submodule.Quotient.mk z : DualGroup D h j) = 0 := by
      apply hi
      rw [map_zero]
      apply ContinuousLinearMap.ext
      intro a
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact hT x
    obtain ⟨U,hU⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    exact ⟨U,fun x ↦ congrArg (fun w : closedDual D h j ↦ w.val x) hU⟩
  · intro he
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨T,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨U,hU⟩ := he T.val (fun x ↦ DFunLike.congr_fun ha (Submodule.Quotient.mk x))
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨U,Subtype.ext (ContinuousLinearMap.ext hU)⟩

theorem exactTranspose_iff :
    ExactTranspose D j ↔
    (DualPair.weakTranspose (D j)).range = DualPair.weakAnnihilator (D j).ker := by
  constructor
  · intro he
    apply le_antisymm (DualPair.transpose_range_le_annihilator (D j))
    intro T hT
    obtain ⟨U,hU⟩ := he T (fun x ↦ hT x.val x.property)
    exact ⟨U,ContinuousLinearMap.ext hU⟩
  · intro he T hT
    have hT' : T ∈ DualPair.weakAnnihilator (D j).ker := fun x hx ↦ hT ⟨x,hx⟩
    rw [← he] at hT'
    obtain ⟨U,hU⟩ := hT'
    exact ⟨U,fun x ↦ DFunLike.congr_fun hU x⟩

end ANNS.ChapterIII.DolbeaultQuotient
