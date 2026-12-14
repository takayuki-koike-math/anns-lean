module

public import ANNS.ChapterI.RadonCurrents

/-! # Ordinary smooth scalar test functions as actual trivial-line sections -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (C : CoordinateCover (E := E) (r := 1) (Trivial M (Fin 1 → ℂ)))

def scalarSection (φ : M → ℂ) (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ φ) :
    ContMDiffSection 𝓘(ℝ,E) (Fin 1 → ℂ) ∞ (Trivial M (Fin 1 → ℂ)) :=
  ⟨fun x _ ↦ φ x,by
    intro x
    let e := Trivial.trivialization M (Fin 1 → ℂ)
    let : MemTrivializationAtlas e := ⟨rfl⟩
    apply (e.contMDiffAt_section_iff (mem_univ x)).mpr
    exact ((ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℂ)).contMDiff.comp hφ) x⟩

def scalarFamily (φ : M → ℂ) (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ φ) : C.compatible :=
  C.sectionFamily (scalarSection φ hφ)

theorem scalarFamily_glue (φ : M → ℂ) (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ φ) (x : M) :
    C.glue (C.scalarFamily φ hφ) x = fun _ ↦ φ x :=
  congrArg (fun s : ContMDiffSection 𝓘(ℝ,E) (Fin 1 → ℂ) ∞ (Trivial M (Fin 1 → ℂ)) ↦ s x)
    (C.glue_sectionFamily (scalarSection φ hφ))

theorem scalarFunction_scalarFamily (φ : M → ℂ)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ φ) (x : M) :
    C.scalarFunction (C.scalarFamily φ hφ) x=φ x :=
  congrFun (C.scalarFamily_glue φ hφ x) 0

def scalarTest (K : CompactExhaustion M) (φ : M → ℂ)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ φ) (hs : HasCompactSupport φ) : C.TestSpace K :=
  ⟨C.scalarFamily φ hφ,tsupport φ,hs,by
    intro x hx
    change C.glue (C.scalarFamily φ hφ) x=0
    rw [C.scalarFamily_glue]
    funext i
    exact image_eq_zero_of_notMem_tsupport hx⟩

theorem scalarTest_apply (K : CompactExhaustion M) (φ : M → ℂ)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ φ) (hs : HasCompactSupport φ) (x : M) :
    C.scalarFunction (C.scalarTest K φ hφ hs).val x=φ x :=
  C.scalarFunction_scalarFamily φ hφ x

end ANNS.SmoothBundle.CoordinateCover
