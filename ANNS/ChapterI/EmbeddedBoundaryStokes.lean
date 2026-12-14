module

public import ANNS.ChapterI.EmbeddedBoundaryLocalStokes
public import ANNS.ChapterI.EmbeddedBoundaryGluing

/-! # Stokes for a properly embedded smooth submanifold in arbitrary codimension

No compactness of the submanifold is needed. The ambient test form is
compactly supported. Its localized pieces add back to the original form
before exterior differentiation.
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

namespace ANNS.EmbeddedBoundary.Atlas
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instSumModelAdd (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instSumModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instSumModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instSumFiberAdd (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

variable {ι κ : Type*} (B : Atlas E Y n ι) (D : Atlas E Y n κ)

/-- Outward boundary integration as a finite sum of ordinary face integrals. -/
def boundarySum {L : Set M} (P : B.Splitting L) (f : SmoothForms (m := n) A) : ℂ :=
  ∑ i : P.Index,(B.patch (P.chart i)).trace A (weight A (P.weight i) f)

variable [T2Space M]

theorem stokes_partition (L : Compacts M) (P : B.Splitting L) (f : SmoothForms (m := n) A)
    (hf : f ∈ (A.formCover (Fin n)).supported L) :
    B.total A P (smoothD A f)=B.boundarySum A P f := by
  let g : P.Index → SmoothForms (m := n) A := fun i ↦ weight A (P.weight i) f
  have h (i : P.Index) :
      B.total A P (smoothD A (g i))=(B.patch (P.chart i)).trace A (g i) := by
    let K : Compacts M := ⟨tsupport (P.weight i),P.compact i⟩
    have hK : g i ∈ (A.formCover (Fin n)).supported K := weight_supported A _ f
    have hL : g i ∈ (A.formCover (Fin n)).supported L := weight_supported_of_supported A _ f hf
    rw [B.total_patch A P K (P.chart i) (P.subordinate i) _
      (smoothD_supported A L.isCompact.isClosed _ hL) (smoothD_supported A K.isCompact.isClosed _ hK)]
    exact (B.patch (P.chart i)).local_stokes A B.closed K (P.subordinate i) _ hK
  change B.total A P (smoothDCLM A f)=_
  have he : ∑ i : P.Index,g i=f := weight_sum A P f hf
  calc
    _ = B.total A P (smoothDCLM A (∑ i : P.Index,g i)) := by rw [he]
    _ = ∑ i : P.Index,B.total A P (smoothD A (g i)) := by
      rw [map_sum,map_sum]
      rfl
    _ = _ := Finset.sum_congr rfl fun i _ ↦ h i

theorem boundarySum_change (K L : Compacts M) (P : B.Splitting K) (R : D.Splitting L)
    (h : ∀ i j,(B.patch i).Agrees (D.patch j)) (f : SmoothForms (m := n) A)
    (hf : f ∈ (A.formCover (Fin n)).supported K)
    (hg : f ∈ (A.formCover (Fin n)).supported L) :
    B.boundarySum A P f=D.boundarySum A R f := by
  rw [← B.stokes_partition A K P f hf,← D.stokes_partition A L R f hg]
  exact B.total_change A D P R h _ (smoothD_supported A K.isCompact.isClosed f hf)
    (smoothD_supported A L.isCompact.isClosed f hg)

def boundary : Set M := {x | ∃ i,∃ z : Fin n → ℝ,
    Patch.face z ∈ (B.patch i).domain ∧ (B.patch i).param (Patch.face z)=x}

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem boundary_subset : B.boundary ⊆ Y := by
  rintro _ ⟨i,z,hz,rfl⟩
  exact ((B.patch i).maps ((B.patch i).face_mem hz)).1

omit [T2Space M] in
theorem boundarySum_vanishes {L : Set M} (P : B.Splitting L) (f : SmoothForms (m := n) A)
    (hf : ∀ x ∈ B.boundary,scalarForm A f x=0) :
    B.boundarySum A P f=0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Patch.trace_vanishes
  intro z hz
  have h := hf _ ⟨P.chart i,z,hz,rfl⟩
  simp only [weight_scalar,h]
  ext v
  simp

end ANNS.EmbeddedBoundary.Atlas
