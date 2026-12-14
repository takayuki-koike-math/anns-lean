module

public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Mathlib.Analysis.Complex.Basic

/-! # ANNS I.6.1–2: topological vector spaces, without a Hausdorff assumption

The seven parts of Mini-Exercise I.6.1 follow the constructions in Appendix,
pp. 817–819. In particular, the quotient has its quotient topology. The absorption
statement uses positive real dilations, exactly as in ANNS; the stronger mathlib
notion `Absorbent ℂ` is also exported.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace ANNS.TVS

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- ANNS's absorption condition, with positive real dilations. -/
def Absorbing (U : Set V) : Prop :=
  ∀ x : V, ∃ t : ℝ, 0 < t ∧ x ∈ (t : ℂ) • U

/-- mathlib's absorption condition implies the one used in ANNS. -/
theorem absorbing_of_absorbent {U : Set V} (h : Absorbent ℂ U) : Absorbing U := by
  intro x
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (h x)
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  apply hr _ _ (mem_singleton x)
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (le_trans zero_le_one (le_max_right r 1))] using le_max_left r 1

end ANNS.TVS

namespace ANNS.ChapterI

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

/-- I.6.1(i): translation by `b` is a homeomorphism. -/
def mini_6_1_i (b : V) : V ≃ₜ V := Homeomorph.addRight b

omit [Module ℂ V] [ContinuousSMul ℂ V] in
@[simp] theorem mini_6_1_i_apply (b x : V) : mini_6_1_i b x = x + b := rfl

omit [IsTopologicalAddGroup V] in
/-- The stronger, standard absorption property of a zero neighborhood. -/
theorem mini_6_1_ii_absorbent {U : Set V} (hU : U ∈ 𝓝 (0 : V)) : Absorbent ℂ U :=
  absorbent_nhds_zero hU

omit [IsTopologicalAddGroup V] in
/-- I.6.1(ii), in ANNS's positive-real-dilation convention. -/
theorem mini_6_1_ii {U : Set V} (hU : U ∈ 𝓝 (0 : V)) : TVS.Absorbing U :=
  TVS.absorbing_of_absorbent (mini_6_1_ii_absorbent hU)

omit [Module ℂ V] [ContinuousSMul ℂ V] in
/-- I.6.1(iii): a zero neighborhood whose sum with itself lies in `U`. -/
theorem mini_6_1_iii {U : Set V} (hU : U ∈ 𝓝 (0 : V)) :
    ∃ W ∈ 𝓝 (0 : V), W + W ⊆ U := by
  obtain ⟨W, ho, hz, hw⟩ := exists_open_nhds_zero_add_subset hU
  exact ⟨W, ho.mem_nhds hz, hw⟩

omit [Module ℂ V] [ContinuousSMul ℂ V] in
/-- I.6.1(iv): the sum of an open set and any set is open. -/
theorem mini_6_1_iv {A B : Set V} (hA : IsOpen A) : IsOpen (A + B) := hA.add_right

omit [IsTopologicalAddGroup V] in
/-- I.6.1(v): a balanced absorbing zero neighborhood contained in `U`. -/
theorem mini_6_1_v {U : Set V} (hU : U ∈ 𝓝 (0 : V)) :
    ∃ W ∈ 𝓝 (0 : V), W ⊆ U ∧ Balanced ℂ W ∧ TVS.Absorbing W := by
  obtain ⟨W, ⟨hw, hb⟩, hsub⟩ := (nhds_basis_balanced ℂ V).mem_iff.mp hU
  exact ⟨W, hw, hsub, hb, mini_6_1_ii hw⟩

omit [Module ℂ V] [ContinuousSMul ℂ V] in
/-- I.6.1(vi): closed plus compact is closed, without a separation hypothesis. -/
theorem mini_6_1_vi {A B : Set V} (hA : IsClosed A) (hB : IsCompact B) :
    IsClosed (A + B) := hA.add_right_of_isCompact hB

/-- I.6.1(vii), subspace topology: addition and scalar multiplication are continuous. -/
theorem mini_6_1_vii_subspace (A : Submodule ℂ V) :
    IsTopologicalAddGroup A ∧ ContinuousSMul ℂ A := ⟨inferInstance, inferInstance⟩

/-- I.6.1(vii), quotient topology: addition and scalar multiplication are continuous. -/
theorem mini_6_1_vii_quotient (A : Submodule ℂ V) :
    IsTopologicalAddGroup (V ⧸ A) ∧ ContinuousSMul ℂ (V ⧸ A) :=
  ⟨inferInstance, inferInstance⟩

omit [ContinuousSMul ℂ V] in
/-- The canonical map in I.6.1(vii) is an open quotient map. -/
theorem mini_6_1_vii_quotient_map (A : Submodule ℂ V) : IsOpenQuotientMap A.mkQ :=
  A.isOpenQuotientMap_mkQ

omit [Module ℂ V] [ContinuousSMul ℂ V] in
/-- I.6.2(i): closure as an intersection of sums with any zero-neighborhood basis. -/
theorem lemma_6_2_i {ι : Type*} {p : ι → Prop} {U : ι → Set V}
    (hU : (𝓝 (0 : V)).HasBasis p U) (A : Set V) :
    closure A = ⋂ i, ⋂ (_ : p i), A + U i := hU.iInter_add_right_eq_closure.symm

omit [Module ℂ V] [ContinuousSMul ℂ V] in
/-- I.6.2(ii): closedness of the origin characterizes Hausdorff TVSs. -/
theorem lemma_6_2_ii : T2Space V ↔ IsClosed ({0} : Set V) :=
  IsTopologicalAddGroup.t2Space_iff_zero_closed

omit [ContinuousSMul ℂ V] in
/-- I.6.2(iii): the quotient is Hausdorff exactly when the subspace is closed. -/
theorem lemma_6_2_iii (A : Submodule ℂ V) : T2Space (V ⧸ A) ↔ IsClosed (A : Set V) := by
  constructor
  · intro h
    have hp : A.mkQ ⁻¹' ({0} : Set (V ⧸ A)) = (A : Set V) := by
      ext x
      exact Submodule.Quotient.mk_eq_zero A
    rw [← hp]
    exact isClosed_singleton.preimage A.continuous_mkQ
  · intro h
    let := h
    infer_instance

/-- The Hausdorffization described immediately after I.6.2. -/
theorem hausdorffization_isHausdorff :
    T2Space (V ⧸ (⊥ : Submodule ℂ V).topologicalClosure) :=
  (lemma_6_2_iii _).mpr (Submodule.isClosed_topologicalClosure _)

end ANNS.ChapterI
