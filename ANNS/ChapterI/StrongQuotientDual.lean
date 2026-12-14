module

public import ANNS.ChapterI.StrongDualTopology
public import ANNS.ChapterI.FrechetQuotient
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Strong duals of quotients and bounded lifting, ANNS I.6.52(iii)

The bounded-lifting condition is imposed on the quotient by the closure,
exactly as in ANNS. It is not inferred from the quotient topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology

namespace ANNS.QuotientDual

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
variable [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
variable (S : Submodule ℂ E)

/-- Continuous functionals vanishing on the subspace, with the strong subspace topology. -/
def annihilator : Submodule ℂ (StrongDual ℂ E) := (ContinuousLinearMap.precomp ℂ S.subtypeL).ker

omit [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] in
theorem annihilator_vanishes (l : annihilator S) {x : E} (hx : x ∈ S) : l.val x = 0 :=
  congrArg (fun t : StrongDual ℂ S ↦ t ⟨x, hx⟩) l.property

/-- A continuous annihilating functional descends to the actual quotient topology. -/
def descend : annihilator S →ₗ[ℂ] StrongDual ℂ (E ⧸ S) where
  toFun l := S.liftQL l.val (fun _ hx ↦ annihilator_vanishes S l hx)
  map_add' l k := by
    ext x
    obtain ⟨x, rfl⟩ := S.mkQ_surjective x
    rfl
  map_smul' c l := by
    ext x
    obtain ⟨x, rfl⟩ := S.mkQ_surjective x
    rfl

/-- The quotient by the closure is the Hausdorff quotient relevant to bounded lifting. -/
def hausdorffMap : (E ⧸ S) →L[ℂ] (E ⧸ S.topologicalClosure) :=
  S.liftQL S.topologicalClosure.mkQL (fun _ hx ↦
    (Submodule.Quotient.mk_eq_zero _).mpr (S.le_topologicalClosure hx))

theorem vanish_on_closure (l : annihilator S) : S.topologicalClosure ≤ l.val.ker :=
  S.topologicalClosure_minimal (fun _ hx ↦ annihilator_vanishes S l hx) l.val.isClosed_ker

theorem eq_of_mkClosure_eq (l : annihilator S) {x y : E}
    (h : S.topologicalClosure.mkQ x = S.topologicalClosure.mkQ y) : l.val x = l.val y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply vanish_on_closure S l
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change S.topologicalClosure.mkQ (x - y) = 0
  rw [map_sub, h, sub_self]

/-- The bounded lifting hypothesis in I.6.52(iii), stated on the Hausdorff quotient. -/
def BoundedLifts : Prop :=
  ∀ K : Set (E ⧸ S.topologicalClosure), Bornology.IsVonNBounded ℂ K →
    ∃ D : Set E, Bornology.IsVonNBounded ℂ D ∧ K ⊆ S.topologicalClosure.mkQ '' D

/-- Descent is strongly continuous under the precise Hausdorff bounded-lifting condition. -/
theorem continuous_descend (hlift : BoundedLifts S) : Continuous (descend S) := by
  let : AddCommGroup (annihilator S) := (annihilator S).addCommGroup
  let : Module ℂ (annihilator S) := (annihilator S).module
  apply continuous_of_continuousAt_zero (descend S)
  rw [ContinuousAt, map_zero, ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
  rintro ⟨K, V⟩ ⟨hK, hV⟩
  obtain ⟨D, hD, hcover⟩ := hlift ((hausdorffMap S) '' K) (hK.image (hausdorffMap S))
  have hev := ContinuousLinearMap.eventually_nhds_zero_mapsTo (σ := RingHom.id ℂ) hD hV
  have hs := (annihilator S).subtypeL.continuous.tendsto 0
  rw [map_zero] at hs
  filter_upwards [hs hev] with l hl
  intro y hy
  obtain ⟨x, rfl⟩ := S.mkQ_surjective y
  obtain ⟨z, hz, heq⟩ := hcover ⟨S.mkQ x, hy, rfl⟩
  change l.val x ∈ V
  change S.topologicalClosure.mkQ z = S.topologicalClosure.mkQ x at heq
  rw [← eq_of_mkClosure_eq S l heq]
  exact hl hz

/-- Bundled strong continuity of descent. -/
def descendCLM (hlift : BoundedLifts S) : annihilator S →L[ℂ] StrongDual ℂ (E ⧸ S) :=
  ⟨descend S, continuous_descend S hlift⟩

/-- A continuous section of the Hausdorff quotient supplies bounded lifts. -/
theorem boundedLifts_of_section (s : (E ⧸ S.topologicalClosure) →L[ℂ] E)
    (hs : RightInverse s S.topologicalClosure.mkQ) : BoundedLifts S := by
  intro K hK
  refine ⟨s '' K, hK.image s, ?_⟩
  intro x hx
  exact ⟨s x, ⟨x, hx, rfl⟩, hs x⟩

/-- I.6.53: a finite-dimensional Hausdorff quotient always has bounded lifts. -/
theorem boundedLifts_of_finiteDimensional [FiniteDimensional ℂ (E ⧸ S.topologicalClosure)] :
    BoundedLifts S := by
  let : IsClosed (S.topologicalClosure : Set E) := S.isClosed_topologicalClosure
  obtain ⟨s, hs⟩ := S.topologicalClosure.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr S.topologicalClosure.mkQ_surjective)
  apply boundedLifts_of_section S ⟨s, s.continuous_of_finiteDimensional⟩
  intro x
  exact congrArg (fun t : (E ⧸ S.topologicalClosure) →ₗ[ℂ] (E ⧸ S.topologicalClosure) ↦ t x) hs

/-- I.6.53: zero boundaries in a Hausdorff space also have bounded lifts. -/
theorem boundedLifts_bot [T2Space E] : BoundedLifts (⊥ : Submodule ℂ E) := by
  have hc : (⊥ : Submodule ℂ E).topologicalClosure = ⊥ := by
    have h : IsClosed ((⊥ : Submodule ℂ E) : Set E) := by
      convert (isClosed_singleton : IsClosed ({0} : Set E)) using 1
    exact h.submodule_topologicalClosure_eq
  unfold BoundedLifts
  rw [hc]
  intro K hK
  let s : (E ⧸ (⊥ : Submodule ℂ E)) →L[ℂ] E :=
    (⊥ : Submodule ℂ E).liftQL (ContinuousLinearMap.id ℂ E) (by intro x hx; simpa using hx)
  refine ⟨s '' K, hK.image s, ?_⟩
  intro x hx
  refine ⟨s x, ⟨x, hx, rfl⟩, ?_⟩
  obtain ⟨y, rfl⟩ := (⊥ : Submodule ℂ E).mkQ_surjective x
  rfl

end ANNS.QuotientDual
