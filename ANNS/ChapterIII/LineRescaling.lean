module

public import ANNS.ChapterIII.LineMetricRatio
public import ANNS.ChapterIII.SmoothFunctionAction

/-! # ANNS III.2.21. Unique smooth exponential rescaling -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

theorem psi_unique (f : X → ℝ)
    (he : ∀ (x : X) (u v : V x),
      h'.form x u v = (Real.exp (-f x) : ℂ) * h.form x u v) :
    f = h.ψ h' := by
  funext x
  obtain ⟨a,ha⟩ := L.displays_cover x
  have hk : h.form x (a.basisVector x 0) (a.basisVector x 0) ≠ 0 := (h.pos _ _ (frame_ne a ha)).ne'
  have heq := (he x (a.basisVector x 0) (a.basisVector x 0)).symm.trans
    (h.rescale h' x _ _)
  exact neg_injective (Real.exp_injective
    (Complex.ofReal_injective (mul_right_cancel₀ hk heq)))

theorem mini_2_21_rescale :
    ∃! f : X → ℝ, (∀ a : L.Display, ContDiffOn ℝ ∞ (f ∘ a.e.symm) a.domain) ∧
      ∀ (x : X) (u v : V x), h'.form x u v = (Real.exp (-f x) : ℂ) * h.form x u v :=
  ⟨h.ψ h',⟨h.psi_smooth h',h.rescale h'⟩,fun f hf ↦ h.psi_unique h' f hf.2⟩

theorem complex_psi (U : Opens X) : L.SmoothOn U (fun x ↦ (h.ψ h' x : ℂ)) :=
  fun a ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (h.psi_smooth h' a.val)

theorem psi_formula (a : L.Inside U) :
    (h.complex_psi h' U).read a = h'.φ a.val - h.φ a.val := by
  apply scalar_ext
  intro z hz
  rw [SmoothOn.read_eq _ _ hz,Submodule.coe_sub,Pi.sub_apply,h'.phi_apply a.val ⟨z,hz⟩,
    h.phi_apply a.val ⟨z,hz⟩,h.psi_apply h' a.val (a.val.from_domain hz),Complex.ofReal_sub]

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
