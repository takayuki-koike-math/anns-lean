module

public import ANNS.ChapterIII.DoubleSections
public import ANNS.ChapterIII.CoherentSectionTopology
public import ANNS.ChapterIII.SpaceCoherence

/-! # ANNS v1.2 p.508. The two coefficients of a section on the double point

The metric used here is the one attached by III.2.166 to the structure
sheaf. Both Taylor coefficients are needed to test convergence in that
topology, even though only the first is visible in the residue field.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5800
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry.CoherentSections Oka.Transfer

abbrev scalarModule : Module ℂ functions :=
  complex (SheafOfModules.unit (structureSheaf point)) ⊤

abbrev sectionMetric : MetricSpace functions :=
  metric (complexSpace 1) (complexSpace 1).coherent ⊤

attribute [local instance] scalarModule sectionMetric

theorem smul_functions (c : ℂ) (s : functions) :
    c • s = point.scalar c * s := by
  exact congrArg (fun a : functions ↦ a * s)
    (ρ_id (R := structureSheaf point) (U := ⊤) (point.scalar c))

theorem scalar_value (x : (⊤ : Opens point.space)) (c : ℂ) :
    point.value x (point.scalar c) = c := by
  refine Eq.trans ?_ (point.value_const x c)
  exact congrArg (point.value x) (ρ_id (R := structureSheaf point)
    (U := ⊤) (point.scalar c)).symm

theorem residue_fst (x : (⊤ : Opens point.space)) (s : functions) :
    point.value x s = (read s).fst := by
  conv_lhs => rw [← affine_read s]
  rw [affine,map_add,map_mul,infinitesimal_value,scalar_value,mul_zero,add_zero]

def coeffLinear : functions ≃ₗ[ℂ] ℂ × ℂ where
  toFun s := ((read s).fst,(read s).snd)
  invFun p := affine p.1 p.2
  left_inv := affine_read
  right_inv p := by
    change ((read (affine p.1 p.2)).fst,(read (affine p.1 p.2)).snd) = p
    rw [read_affine]
    rfl
  map_add' x y := by rw [map_add]; rfl
  map_smul' c s := by
    rw [smul_functions,map_mul,read_scalar]
    apply Prod.ext
    · rfl
    · change c * (read s).snd + 0 * (read s).fst = c * (read s).snd
      simp

/-- Coefficients in the usual complex two-dimensional topology. -/
def coefficientHomeomorph : functions ≃L[ℂ] ℂ × ℂ := by
  have h := frechet (complexSpace 1) (complexSpace 1).coherent ⊤
  letI : IsUniformAddGroup functions := h.1
  letI : ContinuousSMul ℂ functions := h.2.2.2.2.1
  exact coeffLinear.symm.toContinuousLinearEquiv.symm

theorem coefficient_apply (s : functions) :
    coefficientHomeomorph s = ((read s).fst,(read s).snd) := rfl

theorem coefficient_symm (a b : ℂ) :
    coefficientHomeomorph.symm (a,b) = affine a b := rfl

theorem section_finrank : Module.finrank ℂ functions = 2 := by
  rw [coeffLinear.finrank_eq,Module.finrank_prod]
  simp

theorem tendsto_iff {I : Type*} {l : Filter I} {s : I → functions} {u : functions}
    (x : (⊤ : Opens point.space)) :
    Tendsto s l (𝓝 u) ↔
      Tendsto (fun i ↦ point.value x (s i)) l (𝓝 (point.value x u)) ∧
      Tendsto (fun i ↦ (read (s i)).snd) l (𝓝 (read u).snd) := by
  have hv : (fun i ↦ point.value x (s i)) = (fun i ↦ (read (s i)).fst) :=
    funext fun i ↦ residue_fst x (s i)
  rw [hv,residue_fst x u]
  constructor
  · intro hs
    have h := (coefficientHomeomorph.continuous.tendsto u).comp hs
    exact ⟨(continuous_fst.tendsto _).comp h,(continuous_snd.tendsto _).comp h⟩
  · rintro ⟨h,k⟩
    have h' : Tendsto (coefficientHomeomorph ∘ s) l (𝓝 (coefficientHomeomorph u)) :=
      h.prodMk_nhds k
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
      (coefficientHomeomorph.symm.continuous.tendsto _).comp h'

/-- The topology obtained from local presentations in III.2.166. -/
theorem topology_eq :
    topology (complexSpace 1) (complexSpace 1).coherent ⊤ =
      TopologicalSpace.induced (fun s : functions ↦ ((read s).fst,(read s).snd)) inferInstance :=
  coefficientHomeomorph.toHomeomorph.isInducing.eq_induced

theorem value_continuous (x : (⊤ : Opens point.space)) :
    Continuous (fun s : functions ↦ point.value x s) := by
  have e : (fun s : functions ↦ point.value x s) = Prod.fst ∘ coefficientHomeomorph :=
    funext (residue_fst x)
  rw [e]
  exact continuous_fst.comp coefficientHomeomorph.continuous

/-- Taking just the residue gives a strictly coarser topology.
In Lean's order the finer topology is the smaller one. -/
theorem finer_than_residue (x : (⊤ : Opens point.space)) :
    topology (complexSpace 1) (complexSpace 1).coherent ⊤ <
      TopologicalSpace.induced (fun s : functions ↦ point.value x s) inferInstance := by
  apply lt_of_le_of_ne (continuous_iff_le_induced.mp (value_continuous x))
  intro e
  have hh : Topology.IsInducing (fun s : functions ↦ point.value x s) := ⟨e⟩
  exact infinitesimal_ne (hh.injective ((infinitesimal_value x).trans (map_zero _).symm))

theorem nilpotent_invisible :
    (∀ x : (⊤ : Opens point.space),
      Tendsto (fun _ : ℕ ↦ point.value x infinitesimal) atTop (𝓝 (point.value x 0))) ∧
    ¬ Tendsto (fun _ : ℕ ↦ infinitesimal) atTop (𝓝 (0 : functions)) := by
  constructor
  · intro x
    rw [infinitesimal_value,map_zero]
    exact tendsto_const_nhds
  · intro h
    exact infinitesimal_ne (tendsto_nhds_unique tendsto_const_nhds h)

end ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint
