module

public import ANNS.Foundations
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.Topology.Compactness.LocallyCompact

/-! # Local Lp spaces and almost-everywhere classes, toward ANNS I.8.15

Local Lp is defined on neighborhoods within the given open domain, including
p = infinity. It is invariant under equality almost everywhere on that domain,
is local for open covers, and is stable under locally bounded norm comparison.
The space below is an actual submodule of mathlib's almost-everywhere quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace ANNS.LocalLp

variable {X F G : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : Measure X} {p : ℝ≥0∞} {U V : Set X} {f : X → F} {g : X → G}

/-- Local Lp on a set, using neighborhoods within that set. -/
def On (f : X → F) (p : ℝ≥0∞) (μ : Measure X) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ W ∈ 𝓝[U] x, MemLp f p (μ.restrict W)

theorem On.mono (hf : On f p μ U) (hVU : V ⊆ U) : On f p μ V := by
  intro x hx
  obtain ⟨W,hW,hfW⟩ := hf x (hVU hx)
  exact ⟨W,(nhdsWithin_mono x hVU) hW,hfW⟩

/-- Local Lp is a property of the a.e. class on the domain. -/
theorem On.congr {g : X → F} (hf : On f p μ U) (hfg : f =ᵐ[μ.restrict U] g) : On g p μ U := by
  intro x hx
  obtain ⟨W,hW,hfW⟩ := hf x hx
  refine ⟨U ∩ W,inter_mem self_mem_nhdsWithin hW,?_⟩
  exact (memLp_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left hfg)).mp
    (MemLp.mono_measure (Measure.restrict_mono inter_subset_right le_rfl) hfW)

theorem on_congr {g : X → F} (hfg : f =ᵐ[μ.restrict U] g) : On f p μ U ↔ On g p μ U :=
  ⟨fun h ↦ h.congr hfg,fun h ↦ h.congr hfg.symm⟩

/-- The local property is independent of the chosen open covering. -/
theorem on_iff_open_cover {ι : Type*} (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hVU : ∀ i, V i ⊆ U) (hcover : ∀ x ∈ U, ∃ i,x ∈ V i) :
    On f p μ U ↔ ∀ i, On f p μ (V i) := by
  constructor
  · exact fun h i ↦ h.mono (hVU i)
  · intro hf x hx
    obtain ⟨i,hi⟩ := hcover x hx
    obtain ⟨W,hW,hfW⟩ := hf i x hi
    rw [(hV i).nhdsWithin_eq hi] at hW
    exact ⟨W,mem_nhdsWithin_of_mem_nhds hW,hfW⟩

/-- Local Lp implies Lp on every compact subset of the domain. -/
theorem On.memLp_compact (hf : On f p μ U) {K : Set X} (hKU : K ⊆ U) (hK : IsCompact K) :
    MemLp f p (μ.restrict K) := by
  refine IsCompact.induction_on (p := fun K ↦ MemLp f p (μ.restrict K)) hK ?_ ?_ ?_ ?_
  · simp
  · intro A Z hAZ hZ
    exact MemLp.mono_measure (Measure.restrict_mono hAZ le_rfl) hZ
  · intro A Z hA hZ
    exact MemLp.mono_measure (Measure.restrict_union_le A Z) (hA.add_measure hZ)
  · exact hf.mono hKU

/-- On an open domain, testing all compact subsets is equivalent to local Lp. -/
theorem on_iff_compact [LocallyCompactSpace X] (hU : IsOpen U) :
    On f p μ U ↔ ∀ K ⊆ U, IsCompact K → MemLp f p (μ.restrict K) := by
  constructor
  · exact fun h K hKU hK ↦ h.memLp_compact hKU hK
  · intro h x hx
    obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset hU hx
    exact ⟨K,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxK),h K hKU hK⟩

theorem on_zero : On (0 : X → F) p μ U := fun _ _ ↦ ⟨U,self_mem_nhdsWithin,MemLp.zero⟩

theorem On.add {g : X → F} (hf : On f p μ U) (hg : On g p μ U) : On (f+g) p μ U := by
  intro x hx
  obtain ⟨W,hW,hfW⟩ := hf x hx
  obtain ⟨Z,hZ,hgZ⟩ := hg x hx
  exact ⟨W ∩ Z,inter_mem hW hZ,
    (MemLp.mono_measure (Measure.restrict_mono inter_subset_left le_rfl) hfW).add
      (MemLp.mono_measure (Measure.restrict_mono inter_subset_right le_rfl) hgZ)⟩

theorem On.const_smul [NormedSpace ℂ F] (hf : On f p μ U) (a : ℂ) : On (a • f) p μ U := by
  intro x hx
  obtain ⟨W,hW,hfW⟩ := hf x hx
  exact ⟨W,hW,hfW.const_smul a⟩

/-- Locally bounded changes of norm preserve local Lp, including p = infinity. -/
theorem On.of_local_norm_bound (hf : On f p μ U) (hg : AEStronglyMeasurable g (μ.restrict U))
    (hbound : ∀ x ∈ U, ∃ W ∈ 𝓝[U] x, ∃ c : ℝ,
      ∀ᵐ y ∂μ.restrict W, ‖g y‖ ≤ c * ‖f y‖) :
    On g p μ U := by
  intro x hx
  obtain ⟨W,hW,hfW⟩ := hf x hx
  obtain ⟨Z,hZ,c,hc⟩ := hbound x hx
  refine ⟨U ∩ (W ∩ Z),inter_mem self_mem_nhdsWithin (inter_mem hW hZ),?_⟩
  apply (MemLp.mono_measure
    (Measure.restrict_mono (inter_subset_right.trans inter_subset_left) le_rfl) hfW).of_le_mul
    (hg.mono_set inter_subset_left)
  exact ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans inter_subset_right) hc

/-- The pointwise locally bounded form used for changes of Hermitian metric. -/
theorem On.of_local_pointwise_bound [OpensMeasurableSpace X]
    (hf : On f p μ U) (hg : AEStronglyMeasurable g (μ.restrict U))
    (hbound : ∀ x ∈ U, ∃ W, IsOpen W ∧ W ∈ 𝓝[U] x ∧
      ∃ c : ℝ, ∀ y ∈ W, ‖g y‖ ≤ c * ‖f y‖) : On g p μ U := by
  apply hf.of_local_norm_bound hg
  intro x hx
  obtain ⟨W,ho,hW,c,hc⟩ := hbound x hx
  refine ⟨W,hW,c,?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  exact hc y hy

/-- Two locally comparable measurable norms give the same local Lp condition. -/
theorem on_iff_of_local_norm_equivalence
    (hf : AEStronglyMeasurable f (μ.restrict U)) (hg : AEStronglyMeasurable g (μ.restrict U))
    (hfg : ∀ x ∈ U, ∃ W ∈ 𝓝[U] x, ∃ c : ℝ,
      ∀ᵐ y ∂μ.restrict W, ‖g y‖ ≤ c * ‖f y‖)
    (hgf : ∀ x ∈ U, ∃ W ∈ 𝓝[U] x, ∃ c : ℝ,
      ∀ᵐ y ∂μ.restrict W, ‖f y‖ ≤ c * ‖g y‖) : On f p μ U ↔ On g p μ U :=
  ⟨fun h ↦ h.of_local_norm_bound hg hfg,fun h ↦ h.of_local_norm_bound hf hgf⟩

/-- Actual local Lp equivalence classes, with equality modulo a.e. equality on U. -/
def classes (p : ℝ≥0∞) (μ : Measure X) (U : Set X) : Submodule ℂ (X →ₘ[μ.restrict U] ℂ) where
  carrier := {f | On f p μ U}
  zero_mem' := on_zero.congr AEEqFun.coeFn_zero.symm
  add_mem' := fun hf hg ↦ (hf.add hg).congr (AEEqFun.coeFn_add _ _).symm
  smul_mem' := fun a _ hf ↦ (hf.const_smul a).congr (AEEqFun.coeFn_smul _ _).symm

/-- The formal space does not depend on which a.e. representative is chosen. -/
theorem mk_mem_classes (f : X → ℂ) (hf : AEStronglyMeasurable f (μ.restrict U)) :
    AEEqFun.mk f hf ∈ classes p μ U ↔ On f p μ U :=
  on_congr (AEEqFun.coeFn_mk f hf)

end ANNS.LocalLp
