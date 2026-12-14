module

public import ANNS.ChapterI.HormanderCriterion

/-! # ANNS I.6.19–20: orthogonal decomposition of a Hilbert complex

An orthogonal decomposition records pairwise orthogonality and equality of the
algebraic sum with the whole space. Thus the conclusions use actual ranges, not
merely a dense sum. The preliminary decomposition explicitly uses closures.
-/

@[expose] public section

open Set Topology
open scoped InnerProductSpace LinearPMap

namespace ANNS.Hilbert

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Three mutually orthogonal subspaces whose algebraic sum is the whole space. -/
structure OrthogonalDecomposition3 (A B H : Submodule ℂ Y) : Prop where
  first_second : A ⟂ B
  first_third : A ⟂ H
  second_third : B ⟂ H
  total : A ⊔ B ⊔ H = ⊤

/-- Every vector has components in the three summands. -/
theorem OrthogonalDecomposition3.exists_components {A B H : Submodule ℂ Y}
    (h : OrthogonalDecomposition3 A B H) (y : Y) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ H, a + b + c = y := by
  have hy : y ∈ A ⊔ B ⊔ H := h.total ▸ Submodule.mem_top
  obtain ⟨z, hz, c, hc, hzc⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hz
  exact ⟨a, ha, b, hb, c, hc, hab ▸ hzc⟩

/-- Orthogonality makes each of the three components unique. -/
theorem OrthogonalDecomposition3.components_unique {A B H : Submodule ℂ Y}
    (h : OrthogonalDecomposition3 A B H) {a a' b b' c c' : Y}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (hc : c ∈ H) (hc' : c' ∈ H) (he : a + b + c = a' + b' + c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hs : (a - a') + (b - b') + (c - c') = 0 := by
    calc
      _ = (a + b + c) - (a' + b' + c') := by abel
      _ = 0 := sub_eq_zero.mpr he
  have hab := h.first_second.inner_eq (A.sub_mem ha ha') (B.sub_mem hb hb')
  have hac := h.first_third.inner_eq (A.sub_mem ha ha') (H.sub_mem hc hc')
  have hbc := h.second_third.inner_eq (B.sub_mem hb hb') (H.sub_mem hc hc')
  have ha0 : a - a' = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simpa only [inner_add_right, hab, hac, add_zero, inner_zero_right] using
      congrArg (fun y ↦ inner ℂ (a - a') y) hs
  have hs2 : b - b' + (c - c') = 0 := by simpa only [ha0, zero_add] using hs
  have hb0 : b - b' = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simpa only [inner_add_right, hbc, add_zero, inner_zero_right] using
      congrArg (fun y ↦ inner ℂ (b - b') y) hs2
  have hc0 : c - c' = 0 := by simpa only [hb0, zero_add] using hs2
  exact ⟨sub_eq_zero.mp ha0, sub_eq_zero.mp hb0, sub_eq_zero.mp hc0⟩

/-- A directly usable existence-and-uniqueness interface for the orthogonal decomposition. -/
theorem OrthogonalDecomposition3.exists_unique_components {A B H : Submodule ℂ Y}
    (h : OrthogonalDecomposition3 A B H) (y : Y) :
    ∃! t : A × B × H, (t.1 : Y) + (t.2.1 : Y) + (t.2.2 : Y) = y := by
  obtain ⟨a, ha, b, hb, c, hc, he⟩ := h.exists_components y
  refine ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), he, ?_⟩
  intro t ht
  obtain ⟨hae, hbe, hce⟩ := h.components_unique t.1.property ha t.2.1.property hb
    t.2.2.property hc (ht.trans he.symm)
  exact Prod.ext (Subtype.ext hae) (Prod.ext (Subtype.ext hbe) (Subtype.ext hce))

/-- Closed orthogonal subspaces and their common orthogonal complement decompose a Hilbert space. -/
theorem decomposition3_of_closed [CompleteSpace Y] (A B : Submodule ℂ Y)
    (ha : IsClosed (A : Set Y)) (hb : IsClosed (B : Set Y)) (hab : A ⟂ B) :
    OrthogonalDecomposition3 A B (Aᗮ ⊓ Bᗮ) := by
  let : CompleteSpace A := ha.completeSpace_coe
  let : CompleteSpace B := hb.completeSpace_coe
  refine ⟨hab, (show Aᗮ ⊓ Bᗮ ⟂ A from inf_le_left).symm,
    (show Aᗮ ⊓ Bᗮ ⟂ B from inf_le_right).symm, ?_⟩
  apply top_unique
  intro y _
  obtain ⟨a, ham, z, hza, hay⟩ := A.exists_add_mem_mem_orthogonal y
  obtain ⟨b, hbm, c, hcb, hbc⟩ := B.exists_add_mem_mem_orthogonal z
  have hca : c ∈ Aᗮ := by
    have hc : c = z - b := by rw [hbc]; abel
    rw [hc]
    exact Aᗮ.sub_mem hza (hab.symm hbm)
  exact Submodule.mem_sup.mpr ⟨a + b, Submodule.mem_sup.mpr ⟨a, ham, b, hbm, rfl⟩,
    c, ⟨hca, hcb⟩, by rw [add_assoc, ← hbc, ← hay]⟩

end ANNS.Hilbert

namespace ANNS.Operator

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]

/-- The harmonic subspace of a two-step Hilbert complex. -/
noncomputable def harmonic (T : Map X Y) (S : Map Y Z) : Submodule ℂ Y := S.ker ⊓ T.adjoint.ker

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A closed operator has a closed kernel, even when its domain is not closed. -/
theorem isClosed_ker (T : Map X Y) (hc : T.IsClosed) : IsClosed (T.ker : Set X) := by
  have he : (T.ker : Set X) = (fun x : X ↦ (x, (0 : Y))) ⁻¹' (T.graph : Set (X × Y)) := by
    ext x
    change x ∈ T.ker ↔ (x, 0) ∈ T.graph
    rw [LinearPMap.mem_ker_iff, T.mem_graph_iff]
    exact ⟨fun ⟨u, hu, hTu⟩ ↦ ⟨u, hu.symm, hTu⟩,
      fun ⟨u, hu, hTu⟩ ↦ ⟨u, hu.symm, hTu⟩⟩
  rw [he]
  exact hc.preimage (continuous_id.prodMk continuous_const)

/-- Reversing a Hilbert complex gives another complex of adjoints. -/
theorem range_adjoint_le_ker_adjoint (T : Map X Y) (S : Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed)
    (hst : T.toFun.range ≤ S.ker) : S.adjoint.toFun.range ≤ T.adjoint.ker := by
  rw [ker_adjoint T hdT]
  apply le_trans _ (Submodule.orthogonal_le hst)
  rw [orthogonal_ker S hdS hcS]
  exact S.adjoint.toFun.range.le_topologicalClosure

/-- I.6.20(i): the harmonic subspace is the orthogonal complement of the sum of ranges. -/
theorem harmonic_eq_orthogonal (T : Map X Y) (S : Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed) :
    harmonic T S = (T.toFun.range ⊔ S.adjoint.toFun.range)ᗮ := by
  have hk := ker_adjoint S.adjoint (adjoint_dense S hdS hcS)
  rw [adjoint_adjoint S hdS hcS] at hk
  have he (A B : Submodule ℂ Y) : (A ⊔ B)ᗮ = Aᗮ ⊓ Bᗮ := by
    ext y
    constructor
    · intro hy
      exact ⟨Submodule.orthogonal_le le_sup_left hy, Submodule.orthogonal_le le_sup_right hy⟩
    · rintro ⟨ha, hb⟩
      rw [Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨a, ham, b, hbm, rfl⟩ := Submodule.mem_sup.mp hz
      rw [inner_add_left, (A.mem_orthogonal y).mp ha a ham,
        (B.mem_orthogonal y).mp hb b hbm, add_zero]
  rw [he, ← ker_adjoint T hdT, ← hk]
  exact inf_comm _ _

/-- I.6.20(ii): the decomposition with closures requires no coercive estimate. -/
theorem closure_range_decomposition (T : Map X Y) (S : Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed)
    (hst : T.toFun.range ≤ S.ker) :
    Hilbert.OrthogonalDecomposition3 T.toFun.range.topologicalClosure
      S.adjoint.toFun.range.topologicalClosure (harmonic T S) := by
  have hk := ker_adjoint S.adjoint (adjoint_dense S hdS hcS)
  rw [adjoint_adjoint S hdS hcS] at hk
  have ho : T.toFun.range.topologicalClosure ⟂ S.adjoint.toFun.range.topologicalClosure := by
    change T.toFun.range.topologicalClosure ≤ S.adjoint.toFun.range.topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, ← hk]
    exact T.toFun.range.topologicalClosure_minimal hst (isClosed_ker S hcS)
  have he : harmonic T S = T.toFun.range.topologicalClosureᗮ ⊓
      S.adjoint.toFun.range.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.orthogonal_closure,
      ← ker_adjoint T hdT, ← hk]
    exact inf_comm _ _
  rw [he]
  exact Hilbert.decomposition3_of_closed _ _ T.toFun.range.isClosed_topologicalClosure
    S.adjoint.toFun.range.isClosed_topologicalClosure ho

/-- An adjoint estimate on the closure of the range suffices to make that range closed.
Projecting onto this closure preserves the adjoint value. -/
theorem isClosed_range_of_estimate (T : Map X Y) (hd : Dense (T.domain : Set X))
    (hc : T.IsClosed) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u : T.adjoint.domain, u.val ∈ T.toFun.range.topologicalClosure →
      ‖u.val‖ ≤ C * ‖T.adjoint u‖) : IsClosed (T.toFun.range : Set Y) := by
  let M := T.toFun.range.topologicalClosure
  have he : M = T.toFun.range := by
    apply le_antisymm _ T.toFun.range.le_topologicalClosure
    intro v hv
    apply (mem_range_iff_adjoint_bound T hd hc v).mpr
    refine ⟨C * ‖v‖, mul_nonneg hC (norm_nonneg _), fun u ↦ ?_⟩
    obtain ⟨a, ha, b, hbM, hab⟩ := M.exists_add_mem_mem_orthogonal u.val
    have hbk : b ∈ T.adjoint.ker := by
      rwa [Submodule.orthogonal_closure, ← ker_adjoint T hd] at hbM
    obtain ⟨w, hbw, hw⟩ := LinearPMap.mem_ker_iff.mp hbk
    have hua : (u - w).val = a := by
      change u.val - w.val = a
      rw [← hbw, hab]; abel
    have hau : T.adjoint (u - w) = T.adjoint u := by
      change T.adjoint.toFun (u - w) = T.adjoint.toFun u
      rw [map_sub, show T.adjoint.toFun w = 0 from hw, sub_zero]
    have hi : Hilbert.innerANNS u.val v = Hilbert.innerANNS (u - w).val v := by
      change inner ℂ v u.val = inner ℂ v (u - w).val
      rw [hua, hab, inner_add_right, (M.mem_orthogonal b).mp hbM v hv, add_zero]
    rw [hi]
    calc
      ‖Hilbert.innerANNS (u - w).val v‖ ≤ ‖v‖ * ‖(u - w).val‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (C * ‖T.adjoint u‖) := mul_le_mul_of_nonneg_left
        (by simpa only [hau] using hb (u - w) (hua ▸ ha)) (norm_nonneg _)
      _ = C * ‖v‖ * ‖T.adjoint u‖ := by ring
  rw [← he]
  exact T.toFun.range.isClosed_topologicalClosure

/-- The estimate in I.6.19, with both domain memberships and the harmonic complement explicit. -/
noncomputable def CoerciveEstimate (T : Map X Y) (S : Map Y Z) (C : ℝ) : Prop :=
  ∀ (u : Y) (ht : u ∈ T.adjoint.domain) (hs : u ∈ S.domain),
    u ∈ (harmonic T S)ᗮ →
      ‖u‖ ^ 2 ≤ C * (‖T.adjoint ⟨u, ht⟩‖ ^ 2 + ‖S ⟨u, hs⟩‖ ^ 2)

/-- The coercive estimate closes the first range. -/
theorem isClosed_range_of_coercive (T : Map X Y) (S : Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hcT : T.IsClosed)
    (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed)
    (hst : T.toFun.range ≤ S.ker) {C : ℝ} (hC : 0 < C)
    (hest : CoerciveEstimate T S C) : IsClosed (T.toFun.range : Set Y) := by
  apply isClosed_range_of_estimate T hdT hcT (Real.sqrt_nonneg C)
  intro u hu
  have hker : u.val ∈ S.ker := T.toFun.range.topologicalClosure_minimal hst
    (isClosed_ker S hcS) hu
  obtain ⟨s, hus, hs⟩ := LinearPMap.mem_ker_iff.mp hker
  have hsu : u.val ∈ S.domain := hus.symm ▸ s.property
  have hse : S ⟨u.val, hsu⟩ = 0 := by
    have he : (⟨u.val, hsu⟩ : S.domain) = s := Subtype.ext hus
    rw [he, hs]
  have h := hest u.val u.property hsu
    ((closure_range_decomposition T S hdT hdS hcS hst).first_third hu)
  rw [hse, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have hsqrt := Real.sq_sqrt hC.le
  have hnon : 0 ≤ Real.sqrt C * ‖T.adjoint u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖u.val‖ - Real.sqrt C * ‖T.adjoint u‖)]

/-- The same estimate is invariant under reversing the complex and taking adjoints. -/
theorem CoerciveEstimate.adjoint (T : Map X Y) (S : Map Y Z)
    (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed) {C : ℝ}
    (h : CoerciveEstimate T S C) : CoerciveEstimate S.adjoint T.adjoint C := by
  unfold CoerciveEstimate harmonic at h ⊢
  rw [adjoint_adjoint S hdS hcS, inf_comm]
  intro u hs ht hu
  simpa only [add_comm] using h u ht hs hu

/-- I.6.19: both actual ranges are closed. -/
theorem closed_ranges_of_coercive (T : Map X Y) (S : Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hcT : T.IsClosed)
    (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed)
    (hst : T.toFun.range ≤ S.ker) {C : ℝ} (hC : 0 < C)
    (hest : CoerciveEstimate T S C) :
    IsClosed (T.toFun.range : Set Y) ∧ IsClosed (S.adjoint.toFun.range : Set Y) := by
  refine ⟨isClosed_range_of_coercive T S hdT hcT hdS hcS hst hC hest, ?_⟩
  exact isClosed_range_of_coercive S.adjoint T.adjoint
    (adjoint_dense S hdS hcS) (LinearPMap.adjoint_isClosed hdS)
    (adjoint_dense T hdT hcT) (LinearPMap.adjoint_isClosed hdT)
    (range_adjoint_le_ker_adjoint T S hdT hdS hcS hst) hC
    (hest.adjoint T S hdS hcS)

/-- I.6.19: the estimate removes both closures from the orthogonal decomposition. -/
theorem range_decomposition_of_coercive (T : Map X Y) (S : Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hcT : T.IsClosed)
    (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed)
    (hst : T.toFun.range ≤ S.ker) {C : ℝ} (hC : 0 < C)
    (hest : CoerciveEstimate T S C) :
    Hilbert.OrthogonalDecomposition3 T.toFun.range S.adjoint.toFun.range (harmonic T S) := by
  have h := closure_range_decomposition T S hdT hdS hcS hst
  obtain ⟨hT, hS⟩ := closed_ranges_of_coercive T S hdT hcT hdS hcS hst hC hest
  have heT : T.toFun.range.topologicalClosure = T.toFun.range := SetLike.coe_injective hT.closure_eq
  have heS : S.adjoint.toFun.range.topologicalClosure = S.adjoint.toFun.range :=
    SetLike.coe_injective hS.closure_eq
  rwa [heT, heS] at h

end ANNS.Operator

namespace ANNS.ChapterI

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]

/-- I.6.20(i), following the Appendix's application of I.6.18. -/
theorem mini_6_20_i (T : Operator.Map X Y) (S : Operator.Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed) :
    Operator.harmonic T S = (T.toFun.range ⊔ S.adjoint.toFun.range)ᗮ :=
  Operator.harmonic_eq_orthogonal T S hdT hdS hcS

/-- I.6.20(ii), equation (8): pairwise orthogonality and the full sum with closures. -/
theorem mini_6_20_ii (T : Operator.Map X Y) (S : Operator.Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed)
    (hst : T.toFun.range ≤ S.ker) :
    Hilbert.OrthogonalDecomposition3 T.toFun.range.topologicalClosure
      S.adjoint.toFun.range.topologicalClosure (Operator.harmonic T S) :=
  Operator.closure_range_decomposition T S hdT hdS hcS hst

/-- I.6.19: the full orthogonal decomposition, with actual ranges and the original estimate. -/
theorem theorem_6_19 (T : Operator.Map X Y) (S : Operator.Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hcT : T.IsClosed)
    (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed)
    (hst : T.toFun.range ≤ S.ker) {C : ℝ} (hC : 0 < C)
    (hest : Operator.CoerciveEstimate T S C) :
    Hilbert.OrthogonalDecomposition3 T.toFun.range S.adjoint.toFun.range (Operator.harmonic T S) :=
  Operator.range_decomposition_of_coercive T S hdT hcT hdS hcS hst hC hest

/-- The closedness of both ranges proved along the way in I.6.19. -/
theorem theorem_6_19_closed_ranges (T : Operator.Map X Y) (S : Operator.Map Y Z)
    (hdT : Dense (T.domain : Set X)) (hcT : T.IsClosed)
    (hdS : Dense (S.domain : Set Y)) (hcS : S.IsClosed)
    (hst : T.toFun.range ≤ S.ker) {C : ℝ} (hC : 0 < C)
    (hest : Operator.CoerciveEstimate T S C) :
    IsClosed (T.toFun.range : Set Y) ∧ IsClosed (S.adjoint.toFun.range : Set Y) :=
  Operator.closed_ranges_of_coercive T S hdT hcT hdS hcS hst hC hest

end ANNS.ChapterI
