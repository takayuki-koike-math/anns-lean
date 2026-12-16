module

public import ANNS.ChapterII.LocalDRNearSupport

/-! # ANNS II.3.65, II.3.73. Cutoffs at a compact set and extension of supported currents to all smooth sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}

namespace OpenCurrents
open Bundle BundleOpenCurrent

variable {r : ℕ} {F : X → Type} [∀ x,AddCommGroup (F x)] [∀ x,Module ℂ (F x)]
    [∀ x,TopologicalSpace (F x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) F)]
    [FiberBundle (Fin r → ℂ) F] [VectorBundle ℂ (Fin r → ℂ) F]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) F) [T2Space X]

open Filter Topology ManifoldOpenPartitions
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X]

/-- A continuous map through one fixed stage of the LF space. -/
theorem exists_cut (K : Compacts X) :
    ∃ u : C.compatible →L[ℂ] C.OpenTestSpace ⊤,
      ∀ s, VanishesNear C K (s - (u s).val) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨L,hL,hKL⟩ := exists_compact_superset K.isCompact
  let a := compactCutoff (E := E) (⟨interior L,isOpen_interior⟩ : Opens X) K hKL
  let v : C.compatible →L[ℂ] C.supported L :=
    (C.smoothMultiply a.weight a.smooth).codRestrict _ (by
      intro f x hx
      change C.glue (C.smoothMultiply a.weight a.smooth f) x = 0
      have hz : a.weight x = 0 := (a.zero_away x (fun h ↦ hx (interior_subset h))).self_of_nhds
      rw [C.smoothMultiply_glue,hz,zero_smul])
  let u := (C.openStageInclusion ⊤ ⟨⟨L,hL⟩,Set.subset_univ _⟩).comp v
  refine ⟨u,?_⟩
  intro s x hx
  filter_upwards [a.one_near x hx] with y hy
  change C.globalEvaluation y (s - C.smoothMultiply a.weight a.smooth s) = 0
  rw [map_sub,sub_eq_zero]
  change C.glue s y = C.glue (C.smoothMultiply a.weight a.smooth s) y
  rw [C.smoothMultiply_glue,show a.weight y = 1 from hy,one_smul]

theorem restriction_injective : Function.Injective (restrictTests C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T h
  obtain ⟨K,hK⟩ := functional_support C T
  obtain ⟨u,hu⟩ := exists_cut C K
  apply ContinuousLinearMap.ext
  intro s
  have he := hK _ (hu s)
  rw [map_sub,sub_eq_zero] at he
  exact he.trans (DFunLike.congr_fun h (u s))

theorem restriction_range (T : Current C ⊤) :
    T ∈ LinearMap.range (restrictTests C) ↔ T ∈ (weights C).compact := by
  constructor
  · rintro ⟨t,rfl⟩
    exact compactRestriction C t
  · intro h
    let K : Compacts X := ⟨(weights C).support T,h⟩
    obtain ⟨u,hu⟩ := exists_cut C K
    refine ⟨T.comp u,ContinuousLinearMap.ext fun f ↦ ?_⟩
    have he := (supported_iff C K T).mp Set.Subset.rfl (f - u f.val) (hu f.val)
    rw [map_sub,sub_eq_zero] at he
    exact he.symm

/-- No compactness assumption on the base, no identification of the LF and
Fréchet topologies. Only the functionals with compact support extend. -/
def dualEquiv : StrongDual ℂ C.compatible ≃ₗ[ℂ] (weights C).compact :=
  (LinearEquiv.ofInjective (restrictTests C) (restriction_injective C)).trans
    (LinearEquiv.ofEq _ _ (Submodule.ext (restriction_range C)))

theorem dualEquiv_apply (T : StrongDual ℂ C.compatible) (f : C.OpenTestSpace ⊤) :
    (show Current C ⊤ from (dualEquiv C T).val) f = T f.val := rfl

end OpenCurrents

end ANNS.ChapterII.LocalDeRham
