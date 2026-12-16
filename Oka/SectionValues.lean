module

public import Oka.StructureSheaf
public import Oka.Family

@[expose] public section
/-! Point evaluations and analytic realizations of the actual structure sheaf. -/
section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Oka.AnalyticSheaf
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X] [ChartedSpace E X]

def sectionValue {D : Opens X} {U : Opens D} (p : U) :
    Section (E := E) D univ U →+* ℂ where
  toFun s := s.val p ⟨mem_univ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem section_ext_value {D : Opens X} {U : Opens D}
    (s t : Section (E := E) D univ U)
    (h : ∀ p : U, sectionValue p s = sectionValue p t) : s = t := by
  apply Subtype.ext
  funext p hp
  exact h p

theorem sectionValue_res {D : Opens X} {U V : Opens D} (f : V ⟶ U)
    (s : Section (E := E) D univ U) (p : V) :
    sectionValue p ((structureSheaf (E := E) D).obj.map f.op s) =
      sectionValue ⟨p.val, f.le p.property⟩ s := rfl

theorem functionOfSection_analytic [FiniteDimensional ℂ E] (D : Opens E) (U : Opens D)
    (s : Section (E := E) D univ U) :
    AnalyticOnNhd ℂ (functionOfSection D U s) (ambientOpen D U) :=
  Cauchy.analyticOnNhd_of_differentiableOn (ambientOpen D U).isOpen
    ((functionOfSection_holomorphic D U s).contDiffOn.differentiableOn (by simp))

def sectionOfAnalytic (D : Opens E) (U : Opens D) (f : E → ℂ)
    (hf : AnalyticOnNhd ℂ f (ambientOpen D U)) : Section (E := E) D univ U :=
  sectionOfFunction D U f
    (contMDiffOn_iff_contDiffOn.mpr (hf.contDiffOn (ambientOpen D U).isOpen.uniqueDiffOn))

@[simp] theorem sectionValue_ofAnalytic (D : Opens E) (U : Opens D)
    (f : E → ℂ) (hf : AnalyticOnNhd ℂ f (ambientOpen D U)) (p : U) :
    sectionValue p (sectionOfAnalytic D U f hf) = f p.val := rfl

@[simp] theorem functionOfSection_value (D : Opens X) (U : Opens D)
    (s : Section (E := E) D univ U) (p : U) :
    functionOfSection D U s (p.val : X) = sectionValue p s :=
  functionOfSection_at D U s p

/-- The analytic and smooth complex-manifold descriptions of holomorphic functions agree. -/
theorem holomorphic_iff_analytic [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f U ↔ AnalyticOnNhd ℂ f U :=
  ⟨fun h => Cauchy.analyticOnNhd_of_differentiableOn hU
      (h.contDiffOn.differentiableOn (by simp)),
    fun h => contMDiffOn_iff_contDiffOn.mpr (h.contDiffOn hU.uniqueDiffOn)⟩

/-- Passing to a function and back recovers the original section. -/
@[simp] theorem sectionOfAnalytic_functionOfSection [FiniteDimensional ℂ E]
    (D : Opens E) (U : Opens D) (s : Section (E := E) D univ U) :
    sectionOfAnalytic D U (functionOfSection D U s) (functionOfSection_analytic D U s) = s := by
  apply section_ext_value
  intro p
  rw [sectionValue_ofAnalytic, functionOfSection_value]

theorem functionOfSection_sectionOfAnalytic (D : Opens E) (U : Opens D)
    (f : E → ℂ) (hf : AnalyticOnNhd ℂ f (ambientOpen D U)) :
    EqOn (functionOfSection D U (sectionOfAnalytic D U f hf)) f (ambientOpen D U) := by
  rintro _ ⟨p, hp, rfl⟩
  exact functionOfSection_value D U _ ⟨p, hp⟩

end
end Oka.AnalyticSheaf
end
