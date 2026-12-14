module

public import ANNS.ChapterI.AdditiveCoveringManifold
public import ANNS.ChapterI.FiniteProductCovering
public import ANNS.ChapterI.ComplexTorusCoordinates
public import Mathlib.Topology.Covering.AddCircle

/-! # The actual quotient torus as a smooth manifold modeled on complex Euclidean space

The additive covering is the existing quotient map. Its local homeomorphism
property follows from the finite product of genuine circle coverings. Thus
the atlas and smoothness of projection and local inverse charts are proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology
open scoped ContDiff Manifold

namespace ANNS.ComplexTorusNative
open WeakWirtinger

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def covering (n : ℕ) : AdditiveCovering (Space n) (TorusL2.Torus (2*n)) where
  projection := ComplexTorus.quotient n
  local_homeomorph :=
    (AlgebraicTopology.isCoveringMap_pi (fun _ : Fin (2*n) ↦ ((↑) : ℝ → AddCircle (1 : ℝ)))
      (fun _ ↦ AddCircle.isCoveringMap_coe (1 : ℝ))).isLocalHomeomorph.comp
        (ComplexTorus.coordinates n).toHomeomorph.isLocalHomeomorph
  surjective := ComplexTorus.quotient_surjective n

instance chartedSpace (n : ℕ) : ChartedSpace (Space n) (TorusL2.Torus (2*n)) :=
  (covering n).chartedSpace

instance isManifold (n : ℕ) : IsManifold 𝓘(ℝ,Space n) ∞ (TorusL2.Torus (2*n)) :=
  (covering n).isManifold

theorem quotient_contMDiff (n : ℕ) :
    ContMDiff 𝓘(ℝ,Space n) 𝓘(ℝ,Space n) ∞ (ComplexTorus.quotient n) :=
  (covering n).projection_contMDiff

theorem contMDiff_iff_lift {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : TorusL2.Torus (2*n) → F} :
    ContMDiff 𝓘(ℝ,Space n) 𝓘(ℝ,F) ∞ f ↔
      ContDiff ℝ ∞ (f ∘ ComplexTorus.quotient n) :=
  (covering n).contMDiff_iff_lift

theorem contMDiff_iff_real_lift {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : TorusL2.Torus (2*n) → F} :
    ContMDiff 𝓘(ℝ,Space n) 𝓘(ℝ,F) ∞ f ↔
      ContDiff ℝ ∞ (TorusL2.lift f) := by
  rw [contMDiff_iff_lift]
  constructor
  · intro h
    simpa only [Function.comp_def,ComplexTorus.quotient_apply,
      ContinuousLinearEquiv.apply_symm_apply,TorusL2.lift] using
      h.comp (ComplexTorus.coordinates n).symm.contDiff
  · intro h
    exact h.comp (ComplexTorus.coordinates n).contDiff

theorem smoothSequence_contMDiff (n : ℕ) (u : TorusL2.Space (2*n)) (k : ℕ) :
    ContMDiff 𝓘(ℝ,Space n) 𝓘(ℝ,ℂ) ∞ (TorusL2.smoothSequence (2*n) u k) :=
  contMDiff_iff_lift.mpr (ComplexTorus.smoothSequence_lift n u k)

end ANNS.ComplexTorusNative
