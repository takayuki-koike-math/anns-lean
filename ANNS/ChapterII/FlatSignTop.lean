module

public import ANNS.ChapterII.FlatSignTelescoping

/-! # ANNS II.3.65, II.3.83 and A.1.5. Top-open forms and the total-complex comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Descent

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open OrderedCech.Comparison NativeCechForms NativeCechFlat
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {ι : Type} (U : ι → Opens M)

open FirstQuadrant ResolutionSign

abbrev Total (m : ℕ) := (signedDiagram c hc A U).total.Cohomology
  (signedDiagram c hc A U).d_square m
abbrev TotalCycle (m : ℕ) := (signedDiagram c hc A U).total.cycles m
abbrev totalClass (m : ℕ) := (signedDiagram c hc A U).total.classOf
  (signedDiagram c hc A U).d_square m

abbrev TopCycle (m : ℕ) := NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A ⊤) m

def topClass (m : ℕ) (x : TopCycle c hc A m) :=
  NativeOpenFlat.topCohomologyEquiv c hc A m
    (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A ⊤) m x)

def moveTop (W : Opens M) (h : W=⊤) (m : ℕ) :
    NativeOpenFlat.Cohomology c hc A ⊤ m ≃ₗ[ℂ] NativeOpenFlat.Cohomology c hc A W m := by
  subst W
  exact LinearEquiv.refl _ _

omit [T2Space M] [SigmaCompactSpace M] in
theorem moveTop_class (W : Opens M) (h : W=⊤) (m : ℕ) (x : TopCycle c hc A m) :
    ∃ y : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A W) m,
      y.val = Open.restriction A W ⊤ le_top x.val ∧
      moveTop c hc A W h m
        (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A ⊤) m x) =
      NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A W) m y := by
  subst W
  exact ⟨x,(Open.restriction_refl A ⊤ x.val).symm,rfl⟩

variable (hu : iSup U = ⊤)

theorem global_move (m : ℕ) (x : TopCycle c hc A m) :
    globalTotalEquiv c hc A U hu m (topClass c hc A m x) =
      globalGeneralTotalEquiv c hc A U m (moveTop c hc A (ambient U) hu m
        (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A ⊤) m x)) := by
  unfold globalTotalEquiv topClass
  simp only [id,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  have e (W : Opens M) (h : W = ⊤) (f : NativeOpenFlat.Cohomology c hc A W m ≃ₗ[ℂ]
      Total c hc A U m) (y : NativeOpenFlat.Cohomology c hc A ⊤ m) :
      (show NativeOpenFlat.Cohomology c hc A ⊤ m ≃ₗ[ℂ] Total c hc A U m by
        rw [h] at f
        exact f) y = f (moveTop c hc A W h m y) := by
    subst W
    rfl
  exact e (ambient U) hu (globalGeneralTotalEquiv c hc A U m) _

def globalEntry (m : ℕ) (x : TopCycle c hc A m) :=
  entry c hc A U m 0 (CechSign.aug ((forms c hc A).K.X m) U x.val)

theorem global_representative (m : ℕ) (x : TopCycle c hc A m) :
    ∃ z : TotalCycle c hc A U m, z.val = globalEntry c hc A U m x ∧
      globalTotalEquiv c hc A U hu m (topClass c hc A m x) = totalClass c hc A U m z := by
  obtain ⟨y,hy,he⟩ := moveTop_class c hc A _ (show ambient U = ⊤ from hu) m x
  refine ⟨globalTotalCycle c hc A U m y,?_,?_⟩
  · refine congrArg (single (Terms c hc A U) 0 m) ?_
    funext t
    change Open.restriction A _ (ambient U) (intersection_le_ambient U t) y.val =
      Open.restriction A (intersection U t) ⊤ le_top x.val
    rw [hy,Open.restriction_comp]
  · rw [global_move,he,globalGeneralTotal_classOf]

end ANNS.ChapterII.LocalDeRham.Descent
