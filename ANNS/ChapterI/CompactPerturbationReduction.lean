module

public import ANNS.ChapterI.FiniteCodimensionClosed
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# The compact finite-dimensional reduction in ANNS I.6.56

This proves the finite-cover and quotient step (14)--(15) in the source,
without an accepted Schwartz theorem. `SchwartzCorrections` proves the
controlled correction series; `Schwartz` assembles the full Fréchet theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped Pointwise

namespace ANNS.CompactPerturbation

section CompactSet
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

/-- A compact set becomes arbitrarily small after quotienting by a finite-dimensional span. -/
theorem compact_mod_finite {C V : Set F} (hC : IsCompact C) (hV : IsOpen V)
    (h0 : (0 : F) ∈ V) :
    ∃ S : Submodule ℂ F, FiniteDimensional ℂ S ∧ S.mkQ '' C ⊆ S.mkQ '' V := by
  classical
  let O : F → Set F := fun b ↦ {y | y - b ∈ V}
  have hO (b : F) : IsOpen (O b) := hV.preimage (continuous_id.sub continuous_const)
  have hcover : C ⊆ ⋃ b, O b := by
    intro y _
    exact mem_iUnion.mpr ⟨y, by simpa [O] using h0⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover O hO hcover
  let S : Submodule ℂ F := Submodule.span ℂ (t : Set F)
  refine ⟨S, FiniteDimensional.span_of_finite ℂ t.finite_toSet, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp (ht hy)
  refine ⟨y - b, hyb, ?_⟩
  have hbS : b ∈ S := Submodule.subset_span hb
  have hbq : S.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hbS
  rw [map_sub, hbq, sub_zero]

end CompactSet

section AlgebraicConclusion
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- The final algebraic step of I.6.56: surjectivity modulo a finite-dimensional
space implies finite-dimensional algebraic cokernel. -/
theorem finiteDimensional_cokernel_of_quotient_surjective (f : E →ₗ[ℂ] F)
    (S : Submodule ℂ F) [FiniteDimensional ℂ S] (hs : Surjective (S.mkQ.comp f)) :
    FiniteDimensional ℂ (F ⧸ f.range) := by
  let l : S →ₗ[ℂ] (F ⧸ f.range) := f.range.mkQ.comp S.subtype
  have hl : Surjective l := by
    intro z
    obtain ⟨y, rfl⟩ := f.range.mkQ_surjective z
    obtain ⟨x, hx⟩ := hs (S.mkQ y)
    have hxy : y - f x ∈ S := by
      apply (Submodule.Quotient.mk_eq_zero S).mp
      change S.mkQ (y - f x) = 0
      rw [map_sub]
      change S.mkQ (f x) = S.mkQ y at hx
      rw [hx, sub_self]
    refine ⟨⟨y - f x, hxy⟩, ?_⟩
    change f.range.mkQ (y - f x) = f.range.mkQ y
    have hfx : f.range.mkQ (f x) = 0 :=
      (Submodule.Quotient.mk_eq_zero f.range).mpr (f.mem_range_self x)
    rw [map_sub, hfx, sub_zero]
  exact Module.Finite.of_surjective l hl

end AlgebraicConclusion

section Operators
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module ℝ E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]

/-- The exact finite-dimensional quotient reduction in I.6.56, for any open linear map T.
The closure of K(U), not just its image, becomes small in the quotient. -/
theorem exists_small_quotient (T K : E →L[ℂ] F) (ho : IsOpenMap T)
    (hK : IsCompactOperator K) :
    ∃ U : Set E, (0 : E) ∈ U ∧ IsOpen U ∧ AbsConvex ℝ U ∧
      IsCompact (closure (K '' U)) ∧
      ∃ S : Submodule ℂ F, FiniteDimensional ℂ S ∧
        S.mkQ '' closure (K '' U) ⊆ S.mkQ '' (T '' ((1 / 2 : ℝ) • U)) := by
  obtain ⟨W, hW, hcompact⟩ :=
    (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image K).mp hK
  obtain ⟨U, hU, hUW⟩ := (nhds_hasBasis_absConvex_open ℝ E).mem_iff.mp hW
  have hc : IsCompact (closure (K '' U)) :=
    hcompact.closure_of_subset ((image_mono hUW).trans subset_closure)
  have hopen : IsOpen ((1 / 2 : ℝ) • U) :=
    (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isOpenMap _ hU.2.1
  have h0 : (0 : F) ∈ T '' ((1 / 2 : ℝ) • U) :=
    ⟨0, ⟨0, hU.1, smul_zero _⟩, T.map_zero⟩
  obtain ⟨S, hS, hs⟩ := compact_mod_finite hc (ho _ hopen) h0
  exact ⟨U, hU.1, hU.2.1, hU.2.2, hc, S, hS, hs⟩

end Operators

section ControlledLifts
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousSMul ℝ E] [TopologicalSpace F]

/-- The compact-cover step behind (17): every compact subset of T(B) has lifts
inside B with a uniform bound in any prescribed balanced zero-neighborhood. -/
theorem compact_uniform_lifts (T : E → F) (ho : IsOpenMap T)
    {C : Set F} (hC : IsCompact C) {B V : Set E} (hB : IsOpen B)
    (hCB : C ⊆ T '' B) (hV : IsOpen V) (h0 : (0 : E) ∈ V) (hbal : Balanced ℝ V) :
    ∃ n : ℕ, C ⊆ T '' (((n : ℝ) + 1) • V ∩ B) := by
  let O (n : ℕ) : Set F := T '' (((n : ℝ) + 1) • V ∩ B)
  have hopen (n : ℕ) : IsOpen (O n) := ho _
    (((Homeomorph.smulOfNeZero ((n : ℝ) + 1) (by positivity)).isOpenMap _ hV).inter hB)
  have hmono : Monotone O := by
    intro n m hnm
    apply image_mono
    apply inter_subset_inter_left
    apply hbal.smul_mono
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hcover : C ⊆ ⋃ n, O n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hCB hy
    have habs : Absorbent ℝ V := absorbent_nhds_zero (hV.mem_nhds h0)
    obtain ⟨r, _, hr⟩ := (habs x).exists_pos
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hrn : r ≤ ‖(n : ℝ) + 1‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    exact mem_iUnion.mpr ⟨n, x, ⟨hr ((n : ℝ) + 1) hrn (mem_singleton x), hx⟩, rfl⟩
  exact hC.elim_directed_cover O hopen hcover hmono.directed_le

end ControlledLifts
end ANNS.CompactPerturbation
