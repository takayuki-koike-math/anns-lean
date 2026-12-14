module

public import ANNS.ChapterI.MeasurableBundleFamilies

/-! # Locally Lp bundle quotients, gluing and canonical changes of the whole cover -/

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
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (p : ℝ≥0∞)

omit [BorelSpace E] in
theorem locallyLpSection_measurable {s : ∀ x,B x} (hs : C.LocallyLpSection μ p s) :
    C.MeasurableSection μ s := by
  intro j i
  have hcover : (⋃ n,(C.compact j).sets n)=(C.chart j).target := by
    ext y
    constructor
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      exact (C.compact j).subset n hn
    · intro hy
      exact mem_iUnion.mpr ((C.compact j).covers y hy)
  rw [← hcover]
  apply aestronglyMeasurable_iUnion_iff.mpr
  intro n
  exact ((hs j i).memLp_compact ((C.compact j).subset n) ((C.compact j).compact n)).aestronglyMeasurable

def compatibleLocallyLpClasses : Submodule ℂ (C.compatibleMeasurableClasses μ) where
  carrier := {f | ∀ j i,f.val j i ∈ LocalLp.classes p μ (C.chart j).target}
  zero_mem' j _i := (LocalLp.classes p μ (C.chart j).target).zero_mem
  add_mem' hf hg j i := (LocalLp.classes p μ (C.chart j).target).add_mem (hf j i) (hg j i)
  smul_mem' a _ hf j i := (LocalLp.classes p μ (C.chart j).target).smul_mem a (hf j i)

def locallyLpClasses : Submodule ℂ (C.MeasurableClasses μ) :=
  (C.compatibleLocallyLpClasses μ p).comap (C.measurableGluingEquiv μ).toLinearMap

omit [BorelSpace E] in
theorem measurableClassMk_mem_locallyLp_iff (s : C.measurableSections μ) :
    C.measurableClassMk μ s ∈ C.locallyLpClasses μ p ↔ C.LocallyLpSection μ p s.val := by
  change (∀ j i,LocalLp.On (C.sectionClasses μ s j i) p μ (C.chart j).target) ↔ _
  have he (j : C.Index) (i : Fin r) := LocalLp.on_congr (p := p) (C.sectionClasses_coe μ s j i)
  simp_rw [he]
  rfl

/-- I.8.15: the local-Lp global quotient is exactly the compatible local-Lp kernel. -/
def locallyLpGluingEquiv : C.locallyLpClasses μ p ≃ₗ[ℂ] C.compatibleLocallyLpClasses μ p :=
  (C.measurableGluingEquiv μ).ofSubmodules (C.locallyLpClasses μ p)
    (C.compatibleLocallyLpClasses μ p) (by
      ext f
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      · intro hf
        refine ⟨(C.measurableGluingEquiv μ).symm f,?_,LinearEquiv.apply_symm_apply _ f⟩
        change C.measurableGluingEquiv μ ((C.measurableGluingEquiv μ).symm f) ∈ C.compatibleLocallyLpClasses μ p
        rwa [LinearEquiv.apply_symm_apply])

variable (D : CoordinateCover (E := E) (r := r) B)
    [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ]

theorem measurableChangeCover_mem_locallyLp_iff (s : C.MeasurableClasses μ) :
    C.measurableChangeCover μ D s ∈ D.locallyLpClasses μ p ↔ s ∈ C.locallyLpClasses μ p := by
  induction s using Submodule.Quotient.induction_on with
  | H s =>
    change C.measurableChangeCover μ D (C.measurableClassMk μ s) ∈ D.locallyLpClasses μ p ↔
      C.measurableClassMk μ s ∈ C.locallyLpClasses μ p
    rw [C.measurableChangeCover_mk,D.measurableClassMk_mem_locallyLp_iff,
      C.measurableClassMk_mem_locallyLp_iff]
    exact (C.locallyLpSection_iff D μ p s.val).symm

/-- The canonical isomorphism for arbitrary cover changes and refinements, including p = infinity. -/
def locallyLpChangeCover : C.locallyLpClasses μ p ≃ₗ[ℂ] D.locallyLpClasses μ p :=
  (C.measurableChangeCover μ D).ofSubmodules (C.locallyLpClasses μ p) (D.locallyLpClasses μ p) (by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact (C.measurableChangeCover_mem_locallyLp_iff μ p D g).mpr hg
    · intro hf
      refine ⟨(C.measurableChangeCover μ D).symm f,?_,LinearEquiv.apply_symm_apply _ f⟩
      apply (C.measurableChangeCover_mem_locallyLp_iff μ p D _).mp
      rwa [LinearEquiv.apply_symm_apply])

theorem locallyLpChangeCover_val (s : C.locallyLpClasses μ p) :
    (C.locallyLpChangeCover μ p D s).val=C.measurableChangeCover μ D s.val := rfl

theorem locallyLpChangeCover_trans (H : CoordinateCover (E := E) (r := r) B)
    (s : C.locallyLpClasses μ p) :
    D.locallyLpChangeCover μ p H (C.locallyLpChangeCover μ p D s)=C.locallyLpChangeCover μ p H s := by
  apply Subtype.ext
  exact C.measurableChangeCover_trans μ D H s.val

def compatibleLocallyLpChangeCover :
    C.compatibleLocallyLpClasses μ p ≃ₗ[ℂ] D.compatibleLocallyLpClasses μ p :=
  (C.locallyLpGluingEquiv μ p).symm.trans
    ((C.locallyLpChangeCover μ p D).trans (D.locallyLpGluingEquiv μ p))

end ANNS.SmoothBundle.CoordinateCover
