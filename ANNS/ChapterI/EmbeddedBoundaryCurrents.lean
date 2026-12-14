module

public import ANNS.ChapterI.EmbeddedBoundaryStokes
public import ANNS.ChapterI.SupportIntegralCurrents

/-! # I.8.22 for the integration current of a proper submanifold with boundary

The boundary current is constructed on the LF test space by summing the
pullbacks to the actual parameter faces with their outward orientations.
Its equality with the transpose of differentiation proves continuity.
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

local instance instCurModelAdd (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurFiberAdd (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

variable {ι κ : Type*} (B : Atlas E Y n ι) (D : Atlas E Y n κ)

variable [T2Space M] [SigmaCompactSpace M] (K : CompactExhaustion M)

def current : StrongDual ℂ ((A.formCover (Fin (n+1))).TestSpace K) :=
  (A.formCover (Fin (n+1))).supportedIntegralCurrent (B.fixed A) (B.fixed_independent A) K

theorem current_apply (f : (A.formCover (Fin (n+1))).TestSpace K)
    (L : Compacts M) (P : B.Splitting L) (hf : f.val ∈ (A.formCover (Fin (n+1))).supported L) :
    B.current A K f=B.total A P f.val := by
  rw [current,SmoothBundle.CoordinateCover.supportedIntegralCurrent_apply _ _ _ _ _ L hf]
  exact B.total_change A B (B.partition L) P B.oriented f.val hf hf

theorem current_change (h : ∀ i j,(B.patch i).Agrees (D.patch j)) :
    B.current A K=D.current A K := by
  apply ContinuousLinearMap.ext
  intro f
  let L := (A.formCover (Fin (n+1))).sectionCarrier f
  have hf := (A.formCover (Fin (n+1))).sectionCarrier_supported f
  rw [B.current_apply A K f L (B.partition L) hf,D.current_apply A K f L (D.partition L) hf]
  exact B.total_change A D _ _ h f.val hf hf

theorem current_change_exhaustion (L : CompactExhaustion M)
    (f : (A.formCover (Fin (n+1))).TestSpace K) :
    B.current A L ((A.formCover (Fin (n+1))).changeExhaustion K L f) = B.current A K f := rfl

/-- Evaluation uses the outward boundary parametrizations. -/
def boundaryValue (f : (A.formCover (Fin n)).TestSpace K) : ℂ :=
  B.boundarySum A (B.partition ((A.formCover (Fin n)).sectionCarrier f)) f.val

theorem boundaryValue_eq (f : (A.formCover (Fin n)).TestSpace K)
    (L : Compacts M) (P : B.Splitting L) (hf : f.val ∈ (A.formCover (Fin n)).supported L) :
    B.boundaryValue A K f=B.boundarySum A P f.val :=
  B.boundarySum_change A B _ L _ P B.oriented _ ((A.formCover (Fin n)).sectionCarrier_supported f) hf

theorem stokes (f : (A.formCover (Fin n)).TestSpace K) :
    B.current A K (testDCLM A K f)=B.boundaryValue A K f := by
  let L := (A.formCover (Fin n)).sectionCarrier f
  have hf := (A.formCover (Fin n)).sectionCarrier_supported f
  rw [B.current_apply A K (testDCLM A K f) L (B.partition L)
    (smoothD_supported A L.isCompact.isClosed f.val hf)]
  exact B.stokes_partition A L _ _ hf

/-- Linearity and continuity follow from the geometric computation. -/
def boundaryCurrent : StrongDual ℂ ((A.formCover (Fin n)).TestSpace K) where
  toFun := B.boundaryValue A K
  map_add' f g := by simp only [← B.stokes A K,map_add]
  map_smul' z f := by simp only [← B.stokes A K,map_smul,RingHom.id_apply]
  cont := by
    have h : B.boundaryValue A K=(B.current A K) ∘ (testDCLM A K) :=
      funext fun f ↦ (B.stokes A K f).symm
    rw [h]
    exact (B.current A K).continuous.comp (testDCLM A K).continuous

theorem boundaryCurrent_apply (f : (A.formCover (Fin n)).TestSpace K)
    (L : Compacts M) (P : B.Splitting L) (hf : f.val ∈ (A.formCover (Fin n)).supported L) :
    B.boundaryCurrent A K f =
      ∑ i : P.Index,(B.patch (P.chart i)).trace A (weight A (P.weight i) f.val) :=
  B.boundaryValue_eq A K f L P hf

theorem boundaryCurrent_vanishes (f : (A.formCover (Fin n)).TestSpace K)
    (hf : ∀ x ∈ B.boundary,scalarForm A f.val x=0) :
    B.boundaryCurrent A K f=0 :=
  B.boundarySum_vanishes A _ _ hf

theorem boundaryCurrent_change (h : ∀ i j,(B.patch i).Agrees (D.patch j)) :
    B.boundaryCurrent A K=D.boundaryCurrent A K := by
  apply ContinuousLinearMap.ext
  intro f
  change B.boundaryValue A K f=D.boundaryValue A K f
  rw [← B.stokes A K,← D.stokes A K,B.current_change A D K h]

theorem boundaryCurrent_change_exhaustion (L : CompactExhaustion M)
    (f : (A.formCover (Fin n)).TestSpace K) :
    B.boundaryCurrent A L ((A.formCover (Fin n)).changeExhaustion K L f)=B.boundaryCurrent A K f := rfl

/-- Remark I.8.22. Here q is the codimension, and the source dimension is n+1. -/
theorem current_stokes (q : ℕ) :
    currentD A K q (B.current A K)=((-1 : ℂ)^(q+1)) • B.boundaryCurrent A K := by
  apply ContinuousLinearMap.ext
  intro f
  rw [currentD_apply,B.stokes A K]
  rfl

end ANNS.EmbeddedBoundary.Atlas
