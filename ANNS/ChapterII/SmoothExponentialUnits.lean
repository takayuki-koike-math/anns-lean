module

public import ANNS.ChapterII.SmoothCechAcyclic
public import ANNS.ChapterII.ContinuousChernClass
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import ANNS.ChapterI.ExponentialSmoothDescent

/-! # ANNS II.3.87. Smooth invertible functions and the map to continuous functions -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace SmoothExponentialSequence
open scoped ContDiff Manifold
open OrderedCech OrderedCech.Comparison ANNS.LineClass Transition OrderedCech.TopologicalComparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 960000

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : TopCat.{0})
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

abbrev val (z : UnitGroup) : ℂ := z.toMul.val

def smoothUnits : AddLocal X UnitGroup where
  pred := fun f ↦ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (val ∘ f)
  res := fun i f hf ↦ (smoothValues E X).res i (val ∘ f) hf
  locality := by
    intro U f hf
    exact (smoothValues E X).locality (val ∘ f) hf
  zero_mem _ := contMDiff_const
  add_mem := by
    intro U f g hf hg
    have h : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1 * z.2) := contDiff_fst.mul contDiff_snd
    have w := h.contMDiff.comp (hf.prodMk_space hg)
    exact w
  neg_mem := by
    intro U f hf x
    have h : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z⁻¹) (val (f x)) := contDiffAt_inv ℝ (f x).toMul.ne_zero
    have w := h.contMDiffAt.comp x (hf x)
    rw [show val ∘ (-f) = (fun z : ℂ ↦ z⁻¹) ∘ val ∘ f from
      funext fun p ↦ Units.val_inv_eq_inv_val (f p).toMul]
    exact w

abbrev units := (smoothUnits E X).sheaf

def forgetScalars : scalars E X ⟶ ExponentialSequence.scalars X :=
  (smoothValues E X).map (ExponentialSequence.continuousValues X ℂ) (AddMonoidHom.id ℂ)
    (fun hf ↦ ContMDiff.continuous hf)

def forgetUnits : units E X ⟶ ExponentialSequence.units X :=
  (smoothUnits E X).map (ExponentialSequence.continuousValues X UnitGroup)
    (AddMonoidHom.id UnitGroup) (by
      intro U f hf
      change Continuous (fun x ↦ (f x).toMul)
      have hc : Continuous (val ∘ f) := ContMDiff.continuous hf
      refine Units.continuous_iff.mpr ⟨hc,?_⟩
      simpa only [Units.val_inv_eq_inv_val] using! (hc.inv₀ (fun x ↦ (f x).toMul.ne_zero)))

def incl : GX X ℤ ⟶ scalars E X :=
  (locallyConstant X ℤ).map (smoothValues E X) (Int.castAddHom ℂ) (by
    intro U f hf x
    have e : ∀ᶠ y in nhds x, f y = f x :=
      (IsLocallyConstant.iff_isOpen_fiber.mp hf (f x)).mem_nhds (show f x = f x from rfl)
    apply (contMDiffAt_const (c := (f x : ℂ))).congr_of_eventuallyEq
    filter_upwards [e] with y hy
    simp [hy])

def exponential : scalars E X ⟶ units E X :=
  (smoothValues E X).map (smoothUnits E X) AnnularExponential.expHom (by
    intro U f hf
    have h : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.exp (z * period)) :=
      ((contDiff_id : ContDiff ℝ ∞ (id : ℂ → ℂ)).mul (contDiff_const (c := period))).cexp
    exact h.contMDiff.comp hf)

end SmoothExponentialSequence

end ANNS.ChapterII
