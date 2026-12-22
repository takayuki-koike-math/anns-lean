module

public import ANNS.ChapterIII.WeierstrassFubiniStudy

/-! # ANNS v1.2 p.516. Values of the sections in the two analytic lifts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

open KodairaEmbedding
open scoped Matrix

/-- Read a section of O(3[o]) at a vector of the tautological line. -/
def functional (x : Torus L) (s : Global (tripleLine L)) :
    Module.Dual ℂ (Tautological.Fiber (parametrization L x)) :=
  ((identify L).val x).symm (ev (tripleLine L) x s)

theorem functional_apply (v : H 3) (x : Torus L) (a : Tautological.Fiber (parametrization L x)) :
    functional L x (tripleSystem L v) a = a.val ⬝ᵥ v := by
  have h : functional L x (tripleSystem L v) = evaluation (n:=2) (parametrization L x) v :=
    (congrArg ((identify L).val x).symm (ev_onTriple L v x)).trans
      (((identify L).val x).symm_apply_apply _)
  rw [h,evaluation_apply]

def values (x : Torus L) (a : Tautological.Fiber (parametrization L x)) : H 3 :=
  fun i ↦ functional L x (tripleSystem L (Pi.single i 1)) a

theorem values_eq (x : Torus L) (a : Tautological.Fiber (parametrization L x)) :
    values L x a = a.val := by
  funext i
  rw [values,functional_apply,dotProduct_single_one]

theorem values_finite {z : ℂ} (hz : z ∉ L.lattice) :
    ∃ a : Tautological.Fiber (parametrization L (project L z)),
      a.val = ![1,℘[L] z,℘'[L] z] ∧ values L (project L z) a = ![1,℘[L] z,℘'[L] z] := by
  let a : Tautological.Fiber (parametrization L (project L z)) :=
    ⟨coordinates L z,Tautological.mem_line _ (coordinates_ne L z)⟩
  have h : a.val = ![1,℘[L] z,℘'[L] z] := by simp [a,coordinates,hz]
  exact ⟨a,h,(values_eq L _ a).trans h⟩

theorem values_zero :
    ∀ᶠ z in 𝓝 (0:ℂ), ∃ a : Tautological.Fiber (parametrization L (project L z)),
      a.val = liftAt L 0 z ∧ a.val ≠ 0 ∧
        values L (project L z) a = ![z^3,z * X₀ L z,Y₀ L z] := by
  filter_upwards [liftAt_line L (Or.inl rfl),Y₀_ne L] with z hz hy
  let a : Tautological.Fiber (parametrization L (project L z)) := ⟨liftAt L 0 z,hz⟩
  refine ⟨a,rfl,?_,?_⟩
  · exact fun he ↦ hy (by simpa [a,liftAt] using congrFun he 2)
  rw [values_eq]
  simp [a,liftAt]

theorem section_injective : Function.Injective (tripleSystem L) := by
  apply (injective_iff_map_eq_zero (tripleSystem L)).mpr
  intro v hv
  have h (z : ℂ) : coordinates L z ⬝ᵥ v = 0 := by
    let a : Tautological.Fiber (parametrization L (project L z)) :=
      ⟨coordinates L z,Tautological.mem_line _ (coordinates_ne L z)⟩
    change a.val ⬝ᵥ v = 0
    rw [← functional_apply L v _ a,hv]
    simp [functional]
  have h₂ : v 2 = 0 := by simpa [coordinates,dotProduct,Fin.sum_univ_succ] using h 0
  obtain ⟨z,hz,ez⟩ := takes_value L 0
  have h₀ : v 0 = 0 := by simpa [coordinates,hz,ez,dotProduct,Fin.sum_univ_succ,h₂] using h z
  obtain ⟨w,hw,ew⟩ := takes_value L 1
  have h₁ : v 1 = 0 := by simpa [coordinates,hw,ew,dotProduct,Fin.sum_univ_succ,h₂,h₀] using h w
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂]

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
