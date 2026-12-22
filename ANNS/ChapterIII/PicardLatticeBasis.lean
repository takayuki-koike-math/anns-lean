module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-! # ANNS III.2.138. A closed countable subgroup with bounded representatives is a full lattice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

theorem countable_discrete (G : Type*) [TopologicalSpace G] [AddCommGroup G]
    [IsTopologicalAddGroup G] [BaireSpace G] [T1Space G] [Countable G] :
    DiscreteTopology G := by
  obtain ⟨x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f:=fun x : G => {x}) (fun _ => isClosed_singleton) (Set.eq_univ_of_forall (fun y => Set.mem_iUnion.mpr ⟨y,rfl⟩))
  have ho : IsOpen ({x} : Set G) := by
    obtain ⟨y,hy⟩ := hx
    have he : y = x := interior_subset hy
    rw [← interior_eq_iff_isOpen]
    exact Subset.antisymm interior_subset (singleton_subset_iff.mpr (he ▸ hy))
  apply discreteTopology_of_isOpen_singleton_zero
  have he : ({0} : Set G) = (fun y : G => y+x) ⁻¹' {x} := by
    ext y
    exact ⟨fun h => (show y = 0 from h) ▸ (zero_add x),fun h => add_right_cancel
      (show y + x = 0 + x from (show y+x = x from h).trans (zero_add x).symm)⟩
  rw [he]
  exact ho.preimage (continuous_id.add continuous_const)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem bounded_span (L : AddSubgroup E) (B : ℝ)
    (hb : ∀ x : E,∃ y : E,x - y ∈ L ∧ ‖y‖ ≤ B) :
    Submodule.span ℝ (L : Set E) = ⊤ := by
  let S := Submodule.span ℝ (L : Set E)
  let _ : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  have h (x : E) : ‖S.mkQ x‖ ≤ B := by
    obtain ⟨y,hy,hb'⟩ := hb x
    have e : S.mkQ x = S.mkQ y :=
      sub_eq_zero.mp ((map_sub S.mkQ x y).symm.trans
        ((Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span hy)))
    rw [e]
    exact (Submodule.Quotient.norm_mk_le S y).trans hb'
  apply top_unique
  intro x _
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ x = 0
  by_contra hx
  have hk := norm_pos_iff.mpr hx
  let c := (|B|+1) / ‖S.mkQ x‖
  have hc : 0 < c := by unfold c; positivity
  have h' := h (c • x)
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc,show c = (|B|+1) / ‖S.mkQ x‖ from rfl,
    div_mul_cancel₀ _ hk.ne'] at h'
  linarith [le_abs_self B]

theorem lattice_basis (L : AddSubgroup E) (hc : IsClosed (L : Set E)) [Countable L]
    (B : ℝ) (hb : ∀ x : E,∃ y : E,x - y ∈ L ∧ ‖y‖ ≤ B) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Submodule.span ℤ (Set.range b) = L.toIntSubmodule := by
  let _ := FiniteDimensional.proper ℝ E
  let M := L.toIntSubmodule
  let _ : CompleteSpace M := hc.completeSpace_coe
  let _ : Countable M := (inferInstance : Countable L)
  let _ : DiscreteTopology M := countable_discrete M
  let _ : IsZLattice ℝ M := ⟨bounded_span L B hb⟩
  let _ := ZLattice.module_finite ℝ M
  let _ := ZLattice.module_free ℝ M
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ M :=
    (Module.finBasis ℤ M).reindex (finCongr (ZLattice.rank ℝ M))
  refine ⟨b.ofZLatticeBasis ℝ M,?_⟩
  have hr : Set.range (b.ofZLatticeBasis ℝ M) = M.subtype '' Set.range b := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext (fun i => b.ofZLatticeBasis_apply ℝ M i))
  rw [hr,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
