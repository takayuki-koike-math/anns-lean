module

public import ANNS.ChapterI.ComplexTorusSmoothFunctions
public import ANNS.ChapterI.AdditiveCoveringTangents
public import ANNS.ChapterI.TorusGradientEnergy

/-! # I.8.38(iii): energy of actual native smooth torus functions

Directional derivatives are defined by `mfderiv` on the genuine quotient
tangent frame. Their comparison with periodic derivatives is proved by the
chain rule, and the resulting native d-bar and negative Laplacian satisfy
the ANNS factor-four energy formula in the actual Haar L2 space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open Set Function MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ComplexTorusNative
open WeakWirtinger
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def tangentFrame {n : ℕ} (x : TorusL2.Torus (2*n)) :
    Space n ≃L[ℝ] TangentSpace 𝓘(ℝ,Space n) x := (covering n).tangentFrame x

theorem tangentFrame_quotient {n : ℕ} (x : Space n) :
    (tangentFrame (ComplexTorus.quotient n x)).toContinuousLinearMap=
      mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,Space n) (ComplexTorus.quotient n) x :=
  (covering n).tangentFrame_eq_projection _ rfl

theorem native_derivative_value {n : ℕ} (f : SmoothFunction n) (v : Space n)
    (x : TorusL2.Torus (2*n)) :
    mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,ℂ) f x (tangentFrame x v)=
      (TorusSmooth.derivative (ComplexTorus.coordinates n v) ((smoothFunctionEquiv n).symm f)).val x := by
  obtain ⟨y,rfl⟩ := ComplexTorus.quotient_surjective n x
  rw [show tangentFrame (ComplexTorus.quotient n y) v=
    mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,Space n) (ComplexTorus.quotient n) y v from
      congrArg (fun L : Space n →L[ℝ] TangentSpace 𝓘(ℝ,Space n) (ComplexTorus.quotient n y) ↦ L v)
        (tangentFrame_quotient y)]
  exact mfderiv_eq_periodic_derivative ((smoothFunctionEquiv n).symm f) y v

def directional {n : ℕ} (v : Space n) (f : SmoothFunction n) : SmoothFunction n :=
  ⟨fun x ↦ mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,ℂ) f x (tangentFrame x v),by
    have h := (smoothFunctionEquiv n
      (TorusSmooth.derivative (ComplexTorus.coordinates n v) ((smoothFunctionEquiv n).symm f))).property
    exact h.congr (fun x ↦ native_derivative_value f v x)⟩

theorem directional_apply {n : ℕ} (v : Space n) (f : SmoothFunction n)
    (x : TorusL2.Torus (2*n)) : directional v f x=
      mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,ℂ) f x (tangentFrame x v) := rfl

theorem directional_equiv {n : ℕ} (v : Space n) (f : TorusSmooth.space (2*n)) :
    directional v (smoothFunctionEquiv n f)=
      smoothFunctionEquiv n (TorusSmooth.derivative (ComplexTorus.coordinates n v) f) := by
  ext x
  exact native_derivative_value (smoothFunctionEquiv n f) v x

def dbar {n : ℕ} (j : Fin n) (f : SmoothFunction n) : SmoothFunction n :=
  (1/2 : ℂ) • (directional (realDirection j) f+Complex.I • directional (imagDirection j) f)

def negativeLaplacian {n : ℕ} (f : SmoothFunction n) : SmoothFunction n :=
  -∑ j : Fin n,(directional (realDirection j) (directional (realDirection j) f)+
    directional (imagDirection j) (directional (imagDirection j) f))

theorem dbar_equiv {n : ℕ} (j : Fin n) (f : TorusSmooth.space (2*n)) :
    dbar j (smoothFunctionEquiv n f)=smoothFunctionEquiv n (TorusWirtinger.dbar j f) := by
  simp only [dbar,TorusWirtinger.dbar,TorusWirtinger.realVector,TorusWirtinger.imagVector,
    directional_equiv,map_smul,map_add]

theorem negativeLaplacian_equiv {n : ℕ} (f : TorusSmooth.space (2*n)) :
    negativeLaplacian (smoothFunctionEquiv n f)=
      smoothFunctionEquiv n (TorusWirtinger.negativeLaplacian f) := by
  simp only [negativeLaplacian,TorusWirtinger.negativeLaplacian,
    TorusWirtinger.realVector,TorusWirtinger.imagVector,directional_equiv,map_neg,map_sum,map_add]

theorem dbar_lift {n : ℕ} (j : Fin n) (f : SmoothFunction n) :
    (dbar j f) ∘ ComplexTorus.quotient n=
      LocalConvolution.dbar j (f ∘ ComplexTorus.quotient n) := by
  obtain ⟨g,rfl⟩ := (smoothFunctionEquiv n).surjective f
  rw [dbar_equiv]
  exact TorusWirtinger.complexCover_dbar j g

theorem negativeLaplacian_lift {n : ℕ} (f : SmoothFunction n) :
    (negativeLaplacian f) ∘ ComplexTorus.quotient n=
      -(Laplacian.laplacian (f ∘ ComplexTorus.quotient n)) := by
  obtain ⟨g,rfl⟩ := (smoothFunctionEquiv n).surjective f
  rw [negativeLaplacian_equiv]
  exact TorusWirtinger.complexCover_negativeLaplacian g

def toL2 (n : ℕ) : SmoothFunction n →ₗ[ℂ] TorusL2.Space (2*n) :=
  (TorusSmooth.toL2 (2*n)).comp (smoothFunctionEquiv n).symm.toLinearMap

theorem toL2_coe {n : ℕ} (f : SmoothFunction n) :
    (toL2 n f : TorusL2.Torus (2*n) → ℂ)=ᵐ[TorusL2.haar (2*n)] f :=
  (show C(TorusL2.Torus (2*n),ℂ) from ⟨f,f.property.continuous⟩).coeFn_toLp
    (p := 2) (𝕜 := ℂ) (TorusL2.haar (2*n))

theorem energy_anns {n : ℕ} (f : SmoothFunction n) :
    Hilbert.innerANNS (toL2 n (negativeLaplacian f)) (toL2 n f)=
      (4 : ℂ)*∑ j : Fin n,((‖toL2 n (dbar j f)‖^2 : ℝ) : ℂ) := by
  obtain ⟨g,rfl⟩ := (smoothFunctionEquiv n).surjective f
  simp only [negativeLaplacian_equiv,dbar_equiv,toL2,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
  exact TorusWirtinger.energy_anns g

end ANNS.ComplexTorusNative
