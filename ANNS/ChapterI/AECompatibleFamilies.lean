module

public import ANNS.ChapterI.AEGluing

/-! # Actual a.e. quotient spaces and compatible local classes

Restriction and gluing give an equivalence of complex vector spaces. The local
classes use the same measure on overlaps; changes of chart measures are handled
separately, rather than assumed in this algebraic gluing construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory

namespace ANNS.AEGluing

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def restrict {U V : Set X} (hVU : V ⊆ U) :
    (X →ₘ[μ.restrict U] ℂ) →ₗ[ℂ] (X →ₘ[μ.restrict V] ℂ) where
  toFun f := f.compQuasiMeasurePreserving id
    ((QuasiMeasurePreserving.id (μ.restrict U)).mono_left
      (Measure.restrict_mono hVU le_rfl).absolutelyContinuous)
  map_add' f g := by
    induction f using AEEqFun.induction_on with | H f hf =>
      induction g using AEEqFun.induction_on with | H g hg =>
        simp only [AEEqFun.mk_add_mk,AEEqFun.compQuasiMeasurePreserving_mk]
        rfl
  map_smul' a f := by
    induction f using AEEqFun.induction_on with | H f hf =>
      simp only [AEEqFun.smul_mk,AEEqFun.compQuasiMeasurePreserving_mk]
      rfl

theorem restrict_coe {U V : Set X} (hVU : V ⊆ U) (f : X →ₘ[μ.restrict U] ℂ) :
    restrict μ hVU f =ᵐ[μ.restrict V] f :=
  AEEqFun.coeFn_compQuasiMeasurePreserving f
    ((QuasiMeasurePreserving.id (μ.restrict U)).mono_left
      (Measure.restrict_mono hVU le_rfl).absolutelyContinuous)

theorem restrict_eq_iff {U W V : Set X} (hVU : V ⊆ U) (hVW : V ⊆ W)
    (f : X →ₘ[μ.restrict U] ℂ) (g : X →ₘ[μ.restrict W] ℂ) :
    restrict μ hVU f=restrict μ hVW g ↔ f =ᵐ[μ.restrict V] g := by
  rw [AEEqFun.ext_iff]
  exact ⟨fun h ↦ (restrict_coe μ hVU f).symm.trans (h.trans (restrict_coe μ hVW g)),
    fun h ↦ (restrict_coe μ hVU f).trans (h.trans (restrict_coe μ hVW g).symm)⟩

variable {ι : Type*} [Countable ι] (U : ι → Set X)

def compatible : Submodule ℂ (∀ i,X →ₘ[μ.restrict (U i)] ℂ) where
  carrier := {f | ∀ i j,restrict μ inter_subset_left (f i)=restrict μ inter_subset_right (f j)}
  zero_mem' := by intro i j; simp only [Pi.zero_apply,map_zero]
  add_mem' := by
    intro f g hf hg i j
    simp only [Pi.add_apply,map_add,hf i j,hg i j]
  smul_mem' := by
    intro a f hf i j
    simp only [Pi.smul_apply,map_smul,hf i j]

omit [Countable ι] in
theorem compatible_ae (f : compatible μ U) (i j : ι) :
    f.val i =ᵐ[μ.restrict (U i ∩ U j)] f.val j :=
  (restrict_eq_iff μ inter_subset_left inter_subset_right (f.val i) (f.val j)).mp (f.property i j)

def restrictFamily : (X →ₘ[μ.restrict (⋃ i,U i)] ℂ) →ₗ[ℂ] compatible μ U where
  toFun f := ⟨fun i ↦ restrict μ (subset_iUnion U i) f,by
    intro i j
    apply (restrict_eq_iff μ inter_subset_left inter_subset_right _ _).mpr
    have hi : restrict μ (subset_iUnion U i) f =ᵐ[μ.restrict (U i ∩ U j)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (restrict_coe μ (subset_iUnion U i) f)
    have hj : restrict μ (subset_iUnion U j) f =ᵐ[μ.restrict (U i ∩ U j)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (restrict_coe μ (subset_iUnion U j) f)
    exact hi.trans hj.symm⟩
  map_add' f g := by apply Subtype.ext; funext i; exact map_add _ f g
  map_smul' a f := by apply Subtype.ext; funext i; exact map_smul _ a f

theorem restrictFamily_injective : Injective (restrictFamily μ U) := by
  intro f g h
  apply AEEqFun.ext
  apply ae_eq_of_cover μ U
  intro i
  have hi := congrArg (fun s : compatible μ U ↦ s.val i) h
  exact (restrict_eq_iff μ (subset_iUnion U i) (subset_iUnion U i) f g).mp hi

def glueClass (hU : ∀ i,MeasurableSet (U i)) (f : compatible μ U) :
    X →ₘ[μ.restrict (⋃ i,U i)] ℂ :=
  AEEqFun.mk (representative U (fun i ↦ f.val i))
    (representative_aestronglyMeasurable μ U hU (fun i ↦ f.val i)
      (fun i ↦ (f.val i).aestronglyMeasurable) (compatible_ae μ U f))

theorem restrictFamily_glueClass (hU : ∀ i,MeasurableSet (U i)) (f : compatible μ U) :
    restrictFamily μ U (glueClass μ U hU f)=f := by
  apply Subtype.ext
  funext i
  apply AEEqFun.ext
  have hg : glueClass μ U hU f =ᵐ[μ.restrict (⋃ i,U i)] representative U (fun i ↦ f.val i) :=
    AEEqFun.coeFn_mk _ _
  have hgi : glueClass μ U hU f =ᵐ[μ.restrict (U i)] representative U (fun i ↦ f.val i) :=
    ae_restrict_of_ae_restrict_of_subset (subset_iUnion U i) hg
  exact (restrict_coe μ (subset_iUnion U i) _).trans
    (hgi.trans (representative_eq_ae μ U hU (fun i ↦ f.val i) (compatible_ae μ U f) i))

/-- Actual a.e. classes on a countable union are exactly compatible local a.e. classes. -/
def coverEquiv (hU : ∀ i,MeasurableSet (U i)) :
    (X →ₘ[μ.restrict (⋃ i,U i)] ℂ) ≃ₗ[ℂ] compatible μ U :=
  LinearEquiv.ofBijective (restrictFamily μ U)
    ⟨restrictFamily_injective μ U,fun f ↦ ⟨glueClass μ U hU f,restrictFamily_glueClass μ U hU f⟩⟩

end ANNS.AEGluing
