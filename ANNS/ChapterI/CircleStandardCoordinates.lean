module

public import ANNS.ChapterI.AdditiveCoveringManifold
public import ANNS.ChapterI.CircleSmoothFunctions
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! # Circle smoothness in the standard `Fin 1` coordinate model

The covering uses the genuine quotient of R by the period. Its smooth atlas
is constructed, and smooth manifold functions are identified with the
actual smooth periodic functions used by the Fourier Sobolev completion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard

def coordinate : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

variable (T : ℝ) [Fact (0 < T)]

def covering : AdditiveCovering (Fin 1 → ℝ) (AddCircle T) where
  projection :=
    { toFun := fun x ↦ (coordinate x : AddCircle T)
      map_zero' := by simp
      map_add' x y := by simp }
  local_homeomorph :=
    (AddCircle.isLocalHomeomorph_coe T).comp coordinate.toHomeomorph.isLocalHomeomorph
  surjective x := by
    refine ⟨coordinate.symm (AddCircle.equivIco T 0 x).val,?_⟩
    change (coordinate (coordinate.symm (AddCircle.equivIco T 0 x).val) : AddCircle T)=x
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact AddCircle.coe_equivIco

instance chartedSpace : ChartedSpace (Fin 1 → ℝ) (AddCircle T) := (covering T).chartedSpace

instance isManifold : IsManifold 𝓘(ℝ,Fin 1 → ℝ) ∞ (AddCircle T) := (covering T).isManifold

theorem projection_contMDiff :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,Fin 1 → ℝ) ∞ ((↑) : ℝ → AddCircle T) := by
  have h := ((covering T).projection_contMDiff).comp coordinate.symm.contDiff.contMDiff
  exact h

theorem contMDiff_iff_periodic_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : AddCircle T → F} :
    ContMDiff 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,F) ∞ f ↔
      ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : AddCircle T)) := by
  rw [(covering T).contMDiff_iff_lift]
  constructor
  · intro h
    exact h.comp coordinate.symm.contDiff
  · intro h
    exact h.comp coordinate.contDiff

local instance normalized_period_pos : Fact (0 < 2*Real.pi) := ⟨CircleSobolev.circle_period_pos⟩

instance complexSMul : SMul ℂ C^∞⟮𝓘(ℝ,Fin 1 → ℝ),AddCircle (2*Real.pi);𝓘(ℝ,ℂ),ℂ⟯ :=
  ⟨fun c f ↦ ⟨fun x ↦ c*f x,by
    let L : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    exact L.contDiff.contMDiff.comp f.property⟩⟩

instance complexModule : Module ℂ C^∞⟮𝓘(ℝ,Fin 1 → ℝ),AddCircle (2*Real.pi);𝓘(ℝ,ℂ),ℂ⟯ :=
  Function.Injective.module ℂ ContMDiffMap.coeFnAddMonoidHom ContMDiffMap.coe_injective (fun _ _ ↦ rfl)

def smoothFunctionEquiv : CircleSobolev.smoothCircle ≃ₗ[ℂ]
    C^∞⟮𝓘(ℝ,Fin 1 → ℝ),AddCircle (2*Real.pi);𝓘(ℝ,ℂ),ℂ⟯ where
  toFun f := ⟨f.val,(contMDiff_iff_periodic_lift (2*Real.pi)).mpr (CircleSobolev.smoothCircle_contDiff f)⟩
  invFun f := ⟨⟨f,f.property.continuous⟩,(contMDiff_iff_periodic_lift (2*Real.pi)).mp f.property⟩
  left_inv f := by rfl
  right_inv f := by rfl
  map_add' f g := by rfl
  map_smul' c f := by rfl

theorem smoothFunctionEquiv_apply (f : CircleSobolev.smoothCircle) (x : AddCircle (2*Real.pi)) :
    smoothFunctionEquiv f x=f.val x := rfl

end ANNS.CircleStandard
