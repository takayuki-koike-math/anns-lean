module

public import ANNS.ChapterI.SmoothSingularInSubset
public import ANNS.ChapterI.SimplexIntervalParameter

/-! # Actual smooth affine homotopies of Euclidean singular simplices

The time parameter is affine on each simplex, so the chosen extension
stays smooth. Convexity alone proves that a simplex and its homotopy stay
inside the same target subset; no smoothing theorem is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function
open scoped ContDiff Manifold

namespace ANNS.SmoothSingular
open SimplexCurrents ManifoldSimplexCurrents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def blendExtension (σ : NearSimplex E E n) (a : E) (f : Fin (n+1) → Fin 2) : NearSimplex E E n where
  map y := (1-intervalParameter f y) • σ.map y+intervalParameter f y • a
  neighborhood := σ.neighborhood
  isOpen := σ.isOpen
  contains := σ.contains
  smooth := contMDiffOn_iff_contDiffOn.mpr
    (((contDiff_const.sub (intervalParameter_smooth f)).contDiffOn.smul
      (contMDiffOn_iff_contDiffOn.mp σ.smooth)).add
        ((intervalParameter_smooth f).contDiffOn.smul contDiffOn_const))

def blend (σ : Simplex E E n) (a : E) (f : Fin (n+1) → Fin 2) : Simplex E E n :=
  ⟨fun x ↦ (1-intervalParameter f x.val) • σ.val x+intervalParameter f x.val • a,
    blendExtension (extension σ) a f,fun x ↦ by
      change (1-intervalParameter f x.val) • (extension σ).map x.val+intervalParameter f x.val • a=_
      rw [extension_apply]⟩

theorem blend_apply (σ : Simplex E E n) (a : E) (f : Fin (n+1) → Fin 2) (x : simplex n) :
    (blend σ a f).val x=(1-intervalParameter f x.val) • σ.val x+intervalParameter f x.val • a := rfl

theorem blend_mem {U : Set E} (hU : Convex ℝ U) (σ : Simplex E E n) (hσ : ∀ x,σ.val x ∈ U)
    (a : E) (ha : a ∈ U) (f : Fin (n+1) → Fin 2) (x : simplex n) : (blend σ a f).val x ∈ U := by
  have ht := intervalParameter_mem f x
  exact hU (hσ x) ha (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)

theorem blend_zero (σ : Simplex E E n) (a : E) : blend σ a (fun _ ↦ 0)=σ := by
  apply Subtype.ext
  funext x
  simp only [blend_apply,intervalParameter_zero,sub_zero,one_smul,zero_smul,add_zero]

theorem blend_one_apply (σ : Simplex E E n) (a : E) (x : simplex n) :
    (blend σ a (fun _ ↦ 1)).val x=a := by
  simp only [blend_apply,intervalParameter_one,sub_self,zero_smul,one_smul,zero_add]

end ANNS.SmoothSingular
