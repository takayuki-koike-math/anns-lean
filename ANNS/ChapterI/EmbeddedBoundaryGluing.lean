module

public import ANNS.ChapterI.EmbeddedBoundaryPieces

/-! # Gluing local integration currents using ordinary ambient partitions

The overlap calculation is applied to forms with two weights. This gives
independence of the support bound, partition and oriented atlas.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.EmbeddedBoundary
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

/-- An oriented atlas using half-space parameters on a closed subset. Outside
the subset one can simply take an empty parameter domain. -/
structure Atlas (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (Y : Set M) (n : ℕ)
    (ι : Type*) where
  closed : IsClosed Y
  patch : ι → Patch E Y n
  covers : ∀ x : M,∃ i,x ∈ (patch i).ambient
  oriented : ∀ i j,(patch i).Agrees (patch j)

namespace Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instModelAdd (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFiberAdd (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

variable {ι κ : Type*} (B : Atlas E Y n ι) (D : Atlas E Y n κ)

abbrev patches (i : ι) := (B.patch i).ambient

abbrev Splitting (K : Set M) := CompactSmoothPartition (E := E) B.patches K

def localized {K : Set M} (P : B.Splitting K) (i : P.Index) :
    StrongDual ℂ (SmoothForms (m := n+1) A) :=
  ((B.patch (P.chart i)).fixedPiece A B.closed
    ⟨tsupport (P.weight i),P.compact i⟩ (P.subordinate i)).comp (weightCLM A (P.weight i))

theorem localized_apply {K : Set M} (P : B.Splitting K) (i : P.Index)
    (f : SmoothForms (m := n+1) A) :
    B.localized A P i f =
      (B.patch (P.chart i)).integral A (weight A (P.weight i) f) :=
  (B.patch (P.chart i)).fixedPiece_apply A B.closed
    ⟨tsupport (P.weight i),P.compact i⟩ (P.subordinate i) _ (weight_supported A (P.weight i) f)

def total {K : Set M} (P : B.Splitting K) : StrongDual ℂ (SmoothForms (m := n+1) A) :=
  ∑ i : P.Index,B.localized A P i

theorem total_apply {K : Set M} (P : B.Splitting K) (f : SmoothForms (m := n+1) A) :
    B.total A P f=∑ i : P.Index,(B.patch (P.chart i)).integral A (weight A (P.weight i) f) := by
  simp only [total,sum_apply,localized_apply]

theorem total_change {K L : Set M} (P : B.Splitting K) (R : D.Splitting L)
    (h : ∀ i j,(B.patch i).Agrees (D.patch j)) (f : SmoothForms (m := n+1) A)
    (hf : f ∈ (A.formCover (Fin (n+1))).supported K)
    (hg : f ∈ (A.formCover (Fin (n+1))).supported L) :
    B.total A P f=D.total A R f := by
  have e (i : P.Index) (j : R.Index) :
      B.localized A P i (weight A (R.weight j) f)=D.localized A R j (weight A (P.weight i) f) := by
    rw [localized_apply,localized_apply,weight_comm]
    apply Patch.integral_agrees A _ _ (h _ _) (P.subordinate i) (R.subordinate j)
    · exact weight_supported_of_supported A _ _ (weight_supported A _ _)
    · exact weight_supported A _ _
  unfold total
  rw [sum_apply,sum_apply]
  calc
    _ = ∑ i : P.Index,∑ j : R.Index,B.localized A P i (weight A (R.weight j) f) := by
      simp_rw [← map_sum,weight_sum A R f hg]
    _ = ∑ j : R.Index,∑ i : P.Index,D.localized A R j (weight A (P.weight i) f) := by
      rw [Finset.sum_comm]
      simp_rw [e]
    _ = _ := by simp_rw [← map_sum,weight_sum A P f hf]

/-- A test supported inside one ambient patch can be integrated there directly. -/
theorem total_patch {K : Set M} (P : B.Splitting K) (L : Compacts M)
    (j : ι) (hL : (L : Set M) ⊆ B.patches j) (f : SmoothForms (m := n+1) A)
    (hf : f ∈ (A.formCover (Fin (n+1))).supported K)
    (hg : f ∈ (A.formCover (Fin (n+1))).supported L) :
    B.total A P f=(B.patch j).integral A f := by
  have e (i : P.Index) :
      B.localized A P i f=(B.patch j).fixedPiece A B.closed L hL (weight A (P.weight i) f) := by
    have ha := weight_supported_of_supported A (P.weight i) f hg
    rw [localized_apply,Patch.fixedPiece_apply _ _ _ _ _ _ ha]
    exact Patch.integral_agrees A _ _ (B.oriented _ _) (P.subordinate i) hL _
      (weight_supported A _ _) ha
  unfold total
  rw [sum_apply]
  simp_rw [e,← map_sum,weight_sum A P f hf]
  exact (B.patch j).fixedPiece_apply A B.closed L hL f hg

variable [T2Space M] [SigmaCompactSpace M]

def partition (K : Compacts M) : B.Splitting (K : Set M) :=
  Classical.choice (CompactSmoothPartition.exists_of_isCompact K.isCompact
    (fun i ↦ (B.patch i).open_ambient) (fun x _ ↦ mem_iUnion.mpr (B.covers x)))

def fixed (K : Compacts M) := B.total A (B.partition K)

theorem fixed_independent (K L : Compacts M) (f : SmoothForms (m := n+1) A)
    (hf : f ∈ (A.formCover (Fin (n+1))).supported K)
    (hg : f ∈ (A.formCover (Fin (n+1))).supported L) :
    B.fixed A K f=B.fixed A L f :=
  B.total_change A B (B.partition K) (B.partition L) B.oriented f hf hg

end Atlas

end ANNS.EmbeddedBoundary
