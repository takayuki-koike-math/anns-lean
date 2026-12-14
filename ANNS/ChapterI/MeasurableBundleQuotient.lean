module

public import ANNS.ChapterI.MeasurableBundleInvariance
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Actual measurable bundle section quotients and canonical cover equivalences -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

def measurableSections : Submodule ℂ (∀ x,B x) where
  carrier := {s | C.MeasurableSection μ s}
  zero_mem' := by
    intro j i
    simp only [sectionCoordinate,Pi.zero_apply,map_zero]
    exact aestronglyMeasurable_const
  add_mem' := by
    intro s t hs ht j i
    simpa only [sectionCoordinate,Pi.add_apply,map_add,Pi.add_def] using (hs j i).add (ht j i)
  smul_mem' := by
    intro a s hs j i
    simpa only [sectionCoordinate,Pi.smul_apply,map_smul,Pi.smul_def] using (hs j i).const_smul a

abbrev MeasurableFamily := ∀ j : C.Index,Fin r → (E →ₘ[μ.restrict (C.chart j).target] ℂ)

def sectionClasses : C.measurableSections μ →ₗ[ℂ] C.MeasurableFamily μ where
  toFun s j i := AEEqFun.mk (fun y ↦ C.sectionCoordinate s.val j y i) (s.property j i)
  map_add' s t := by
    funext j i
    dsimp only [Pi.add_apply]
    rw [AEEqFun.mk_add_mk]
    apply AEEqFun.mk_eq_mk.mpr
    exact Eventually.of_forall (fun y ↦ by simp only [sectionCoordinate,Submodule.coe_add,Pi.add_apply,map_add])
  map_smul' a s := by
    funext j i
    dsimp only [Pi.smul_apply,RingHom.id_apply]
    rw [AEEqFun.smul_mk]
    apply AEEqFun.mk_eq_mk.mpr
    exact Eventually.of_forall (fun y ↦ by simp only [sectionCoordinate,Submodule.coe_smul,Pi.smul_apply,map_smul])

omit [BorelSpace E] in
theorem sectionClasses_coe (s : C.measurableSections μ) (j : C.Index) (i : Fin r) :
    C.sectionClasses μ s j i =ᵐ[μ.restrict (C.chart j).target]
      fun y ↦ C.sectionCoordinate s.val j y i := AEEqFun.coeFn_mk _ _

theorem sectionClasses_eq_iff (s t : C.measurableSections μ) :
    C.sectionClasses μ s=C.sectionClasses μ t ↔ C.AESectionEq μ s.val t.val := by
  constructor
  · intro h j
    have hi (i : Fin r) : (fun y ↦ C.sectionCoordinate s.val j y i) =ᵐ[μ.restrict (C.chart j).target]
        (fun y ↦ C.sectionCoordinate t.val j y i) :=
      AEEqFun.mk_eq_mk.mp (congrArg (fun f : C.MeasurableFamily μ ↦ f j i) h)
    filter_upwards [ae_all_iff.mpr hi,ae_restrict_mem (C.chart j).open_target.measurableSet] with y hy hyt
    have hh := congrArg ((C.trivialization j).symmₗ ℂ ((C.chart j).symm y)) (funext hy)
    simpa only [sectionCoordinate,(C.trivialization j).symmₗ_linearMapAt
      (C.source_subset j ((C.chart j).map_target hyt))] using hh
  · intro h
    funext j i
    apply AEEqFun.mk_eq_mk.mpr
    filter_upwards [h j] with y hy
    exact congrArg (fun v ↦ (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y) v i) hy

/-- The quotient identifies actual measurable sections exactly when they agree chartwise a.e. -/
abbrev MeasurableClasses := C.measurableSections μ ⧸ LinearMap.ker (C.sectionClasses μ)

def measurableClassMk : C.measurableSections μ →ₗ[ℂ] C.MeasurableClasses μ :=
  (LinearMap.ker (C.sectionClasses μ)).mkQ

theorem measurableClassMk_eq_iff (s t : C.measurableSections μ) :
    C.measurableClassMk μ s=C.measurableClassMk μ t ↔ C.AESectionEq μ s.val t.val := by
  rw [← C.sectionClasses_eq_iff μ]
  change Submodule.Quotient.mk s=Submodule.Quotient.mk t ↔ _
  rw [Submodule.Quotient.eq]
  change C.sectionClasses μ (s-t)=0 ↔ _
  rw [map_sub,sub_eq_zero]

variable (D : CoordinateCover (E := E) (r := r) B)
    [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ]

def measurableRepresentativeChange : C.measurableSections μ ≃ₗ[ℂ] D.measurableSections μ where
  toFun s := ⟨s.val,D.measurableSection_of_cover C μ s.val s.property⟩
  invFun s := ⟨s.val,C.measurableSection_of_cover D μ s.val s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def measurableChangeLM : C.MeasurableClasses μ →ₗ[ℂ] D.MeasurableClasses μ :=
  (LinearMap.ker (C.sectionClasses μ)).mapQ (LinearMap.ker (D.sectionClasses μ))
    (C.measurableRepresentativeChange μ D).toLinearMap (by
      intro s hs
      change D.sectionClasses μ (C.measurableRepresentativeChange μ D s)=0
      rw [← map_zero (D.sectionClasses μ),D.sectionClasses_eq_iff]
      apply (C.aeSectionEq_iff D μ s.val 0).mp
      apply (C.sectionClasses_eq_iff μ s 0).mp
      simpa only [map_zero] using (LinearMap.mem_ker.mp hs))

theorem measurableChangeLM_mk (s : C.measurableSections μ) :
    C.measurableChangeLM μ D (C.measurableClassMk μ s)=
      D.measurableClassMk μ (C.measurableRepresentativeChange μ D s) := rfl

/-- Canonical cover independence, on the genuine quotient and preserving every section representative. -/
def measurableChangeCover : C.MeasurableClasses μ ≃ₗ[ℂ] D.MeasurableClasses μ where
  toLinearMap := C.measurableChangeLM μ D
  invFun := D.measurableChangeLM μ C
  left_inv s := by
    induction s using Submodule.Quotient.induction_on with | H s => rfl
  right_inv s := by
    induction s using Submodule.Quotient.induction_on with | H s => rfl

theorem measurableChangeCover_mk (s : C.measurableSections μ) :
    C.measurableChangeCover μ D (C.measurableClassMk μ s)=
      D.measurableClassMk μ (C.measurableRepresentativeChange μ D s) := rfl

theorem measurableChangeCover_trans (H : CoordinateCover (E := E) (r := r) B)
    (s : C.MeasurableClasses μ) :
    D.measurableChangeCover μ H (C.measurableChangeCover μ D s)=C.measurableChangeCover μ H s := by
  induction s using Submodule.Quotient.induction_on with | H s => rfl

end ANNS.SmoothBundle.CoordinateCover
