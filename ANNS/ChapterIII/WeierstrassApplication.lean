module

public import ANNS.ChapterIII.WeierstrassComplexSpace
public import ANNS.ChapterIII.WeierstrassCover
public import ANNS.ChapterIII.ComplexLocalCompact

/-! # The local statement of ANNS III.2.55 with the original analytic traces

The ambient space may have singularities and nilpotents. On each member
we obtain the full compatible subcomplex data of III.2.55.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Topology TopologicalSpace ANNS.SimplicialStars ANNS.ChapterII.Ringed
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations

variable {R : LocRingSpC} {m : ℕ} {A : Set R.space}
    {B : Fin m → Set (vanishing R A).base}

/-- Each ambient neighborhood contains a smaller open neighborhood with
the full nested conclusion. No global triangulation is assumed. -/
theorem theorem_2_55_local (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (x : R.space) {O : Set R.space} (ho : O ∈ 𝓝 x) :
    ∃ V : Set R.space, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      Triangulates ((Subtype.val : V → R.space) ⁻¹' A)
        (fun j => Subtype.val ⁻¹' ((vanishing R A).j '' B j)) := by
  let := h.hausdorff
  let F : Option (Fin m) → Set R.space
    | none => A
    | some j => (vanishing R A).j '' B j
  have hf : ∀ i, AnalyticSubset R (F i) := by
    rintro (_ | j)
    · exact ha
    exact IdealComparison.image_analytic _ _ (finite_vanishing h ha) (hb j)
  obtain ⟨V,hv,hx,hs,_,T,ht⟩ := complex_local_cells h hf x ho
  refine ⟨V,hv,hx,hs,(ht none).triangulates (fun j => ht (some j)) ?_⟩
  rintro j y ⟨z,_,hz⟩
  change y.val ∈ A
  rw [← hz]
  exact (support_vanishing ha).le z.property

/-- The neighborhoods can be chosen countably and locally finitely, with
compact closures subordinate to any given neighborhood assignment. -/
theorem theorem_2_55_cover (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    {O : R.space → Set R.space} (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (U : J → Opens R.space),
      iSup U = ⊤ ∧ LocallyFinite (fun i => (U i : Set R.space)) ∧
      (∀ i, IsCompact (closure (U i : Set R.space))) ∧
      (∀ i, ∃ x ∈ U i, closure (U i : Set R.space) ⊆ O x) ∧
      ∀ i, Triangulates ((Subtype.val : U i → R.space) ⁻¹' A)
        (fun j => Subtype.val ⁻¹' ((vanishing R A).j '' B j)) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let L := {V : Opens R.space // IsCompact (closure (V : Set R.space)) ∧
    (∃ x ∈ V, closure (V : Set R.space) ⊆ O x) ∧
    Triangulates ((Subtype.val : V → R.space) ⁻¹' A)
      (fun j => Subtype.val ⁻¹' ((vanishing R A).j '' B j))}
  have basis (x : R.space) (D : Set R.space) (hd : D ∈ 𝓝 x) :
      ∃ i : L, x ∈ i.val ∧ (i.val : Set R.space) ⊆ D := by
    obtain ⟨K,⟨hk,hc⟩,hK⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem hd (ho x))
    obtain ⟨V,hv,hx,hvK,ht⟩ := theorem_2_55_local h ha hb x hk
    have hcl := closure_minimal hvK hc.isClosed
    exact ⟨⟨⟨V,hv⟩,hc.of_isClosed_subset isClosed_closure hcl,
      ⟨x,hx,fun _ hy => (hK (hcl hy)).2⟩,ht⟩,hx,fun _ hy => (hK (hvK hy)).1⟩
  obtain ⟨J,c,u,he,hf⟩ := Bumping.Support.basis_cover (CompactExhaustion.choice R.space)
    (fun i : L => i.val) basis
  exact ⟨J,c,fun i => (u i).val,he,hf,fun i => (u i).property.1,
    fun i => (u i).property.2.1,fun i => (u i).property.2.2⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
