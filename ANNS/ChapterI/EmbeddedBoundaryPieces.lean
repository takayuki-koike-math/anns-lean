module

public import ANNS.ChapterI.EmbeddedBoundaryOverlap
public import ANNS.ChapterI.ScalarFormWeights

/-! # Compact pieces of the current of a closed submanifold with boundary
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

namespace ANNS.EmbeddedBoundary.Patch
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instModelAdd (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFiberAdd (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

variable (P Q : Patch E Y n) (hY : IsClosed Y)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem param_subset {K : Set M} (hK : K ⊆ P.ambient) :
    P.coord '' (Y ∩ K) ⊆ P.slice := by
  rintro _ ⟨z,hz,rfl⟩
  exact P.inverse_maps ⟨hz.1,hK hz.2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem mem_carrier {K : Set M} {x : Model n} (hx : x ∈ P.slice) (h : P.param x ∈ K) :
    x ∈ P.coord '' (Y ∩ K) :=
  ⟨P.param x,⟨(P.maps hx).1,h⟩,P.coord_param hx⟩

def carrier (K : Compacts M) (hK : (K : Set M) ⊆ P.ambient) : Compacts (Model n) :=
  ⟨P.coord '' (Y ∩ (K : Set M)),(K.isCompact.inter_left hY).image_of_continuousOn
    (P.inverse_smooth.continuousOn.mono (fun _ hz ↦ hK hz.2))⟩

def integral (f : SmoothForms (m := n+1) A) : ℂ := ∫ x in P.slice,P.value (scalarForm A f) x

theorem value_vanishes {K : Set M} (f : SmoothForms (m := n+1) A)
    (hf : f ∈ (A.formCover (Fin (n+1))).supported K) {x : Model n} (hx : P.param x ∉ K) :
    P.value (scalarForm A f) x=0 := by
  unfold value pullback
  rw [scalar_zero A f hf hx]
  exact smul_zero P.sign

theorem integral_local {K : Set M} (hK : K ⊆ Q.ambient) (f : SmoothForms (m := n+1) A)
    (hf : f ∈ (A.formCover (Fin (n+1))).supported K) :
    P.integral A f=∫ x in P.overlap Q,P.value (scalarForm A f) x := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero P.measurable_slice inter_subset_left
  exact fun _ hx ↦ P.value_vanishes A f hf (fun h ↦ hx.2 ⟨hx.1,hK h⟩)

theorem integral_agrees (h : P.Agrees Q) {K L : Set M} (hK : K ⊆ P.ambient)
    (hL : L ⊆ Q.ambient) (f : SmoothForms (m := n+1) A)
    (hf : f ∈ (A.formCover (Fin (n+1))).supported K)
    (hg : f ∈ (A.formCover (Fin (n+1))).supported L) :
    P.integral A f=Q.integral A f := by
  rw [P.integral_local A Q hL f hg,Q.integral_local A P hK f hf]
  exact P.integral_overlap Q h _

def fixedPiece (K : Compacts M) (hK : (K : Set M) ⊆ P.ambient) :
    StrongDual ℂ (SmoothForms (m := n+1) A) :=
  (P.sign : ℂ) • A.compactManifoldCurrent P.param (Pi.basisFun ℝ (Fin (n+1))) (fun _ _ ↦ 1)
    P.open_domain P.smooth
    ((Trivial.homeomorphProd M (Fin 1 → ℂ)).symm.continuous.comp_continuousOn
      (P.smooth.continuousOn.prodMk continuousOn_const))
    (P.carrier hY K hK) ((P.param_subset hK).trans inter_subset_left) volume

theorem fixedPiece_apply (K : Compacts M) (hK : (K : Set M) ⊆ P.ambient)
    (f : SmoothForms (m := n+1) A) (hf : f ∈ (A.formCover (Fin (n+1))).supported K) :
    P.fixedPiece A hY K hK f=P.integral A f := by
  unfold integral
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero P.measurable_slice
    (P.param_subset hK) (fun x hx ↦ P.value_vanishes A f hf (fun h ↦ hx.2 (P.mem_carrier hx.1 h)))]
  unfold fixedPiece value
  rw [smul_apply,SmoothBundle.AdaptedCenters.compactManifoldCurrent_apply,
    integral_smul,Complex.coe_smul]
  simp only [Pi.basisFun_apply]
  rfl

end ANNS.EmbeddedBoundary.Patch
