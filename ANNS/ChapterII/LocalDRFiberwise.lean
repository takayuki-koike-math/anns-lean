module

public import ANNS.ChapterI.SmoothBundleTestTopology

/-! # ANNS II.3.65, II.3.73. A fiberwise identification of smooth sections induces an LF equivalence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open Bundle Set
open scoped ContDiff Manifold
namespace Fiberwise
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X]
    {r t : ℕ} {F G : X → Type} [∀ x,AddCommGroup (F x)] [∀ x,Module ℂ (F x)]
    [∀ x,TopologicalSpace (F x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) F)]
    [FiberBundle (Fin r → ℂ) F] [VectorBundle ℂ (Fin r → ℂ) F]
    [∀ x,AddCommGroup (G x)] [∀ x,Module ℂ (G x)]
    [∀ x,TopologicalSpace (G x)] [TopologicalSpace (TotalSpace (Fin t → ℂ) G)]
    [FiberBundle (Fin t → ℂ) G] [VectorBundle ℂ (Fin t → ℂ) G]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) F)
    (D : SmoothBundle.CoordinateCover (E := E) (r := t) G)

theorem continuous (g : C.compatible →ₗ[ℂ] D.compatible) (θ : ∀ x, F x → G x)
    (hθ : ∀ x, Continuous (θ x))
    (hg : ∀ s x, D.glue (g s) x = θ x (C.glue s x)) : Continuous g := by
  apply FrechetClosedGraph.continuous_of_graph_closed (g.restrictScalars ℝ)
  have hc : IsClosed {p : C.compatible × D.compatible | ∀ x, D.glue p.2 x = θ x (C.glue p.1 x)} := by
    simp_rw [ofPred_forall]
    refine isClosed_iInter fun x ↦ ?_
    let : T2Space (G x) := FiberBundle.t2Space (Fin t → ℂ) G x
    exact isClosed_eq ((D.globalEvaluation x).continuous.comp continuous_snd)
      ((hθ x).comp ((C.globalEvaluation x).continuous.comp continuous_fst))
  convert hc using 1
  ext p
  change (p.2 = g p.1) ↔ ∀ x, D.glue p.2 x = θ x (C.glue p.1 x)
  constructor
  · intro hp x
    rw [hp,hg]
  · intro hp
    exact D.glue_injective (funext fun x ↦ (hp x).trans (hg p.1 x).symm)

variable (e : C.compatible ≃ₗ[ℂ] D.compatible)
    (θ : ∀ x, F x ≃L[ℂ] G x)
    (he : ∀ s x, D.glue (e s) x = θ x (C.glue s x))

def smoothEquiv : C.compatible ≃L[ℂ] D.compatible where
  toLinearEquiv := e
  continuous_toFun := continuous C D _ _ (fun x ↦ (θ x).continuous) he
  continuous_invFun := continuous D C e.symm.toLinearMap (fun x ↦ (θ x).symm)
    (fun x ↦ (θ x).symm.continuous) (fun s x ↦ by
      change C.glue (e.symm s) x = _
      apply (θ x).injective
      rw [ContinuousLinearEquiv.apply_symm_apply,← he,LinearEquiv.apply_symm_apply])

include he in
theorem supported (K : Set X) (s : C.compatible) :
    e s ∈ D.supported K ↔ s ∈ C.supported K := by
  change (∀ x ∉ K, D.glue (e s) x = 0) ↔ ∀ x ∉ K, C.glue s x = 0
  simp only [he,ContinuousLinearEquiv.map_eq_zero_iff]

include he in
theorem compact (s : C.compatible) :
    e s ∈ D.compactSections ↔ s ∈ C.compactSections := by
  constructor
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,(supported C D e θ he K s).mp h⟩
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,(supported C D e θ he K s).mpr h⟩

def compactEquiv : C.compactSections ≃ₗ[ℂ] D.compactSections := e.ofSubmodules _ _ (by
  ext s
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (compact C D e θ he z).mpr hz
  · intro hs
    obtain ⟨z,rfl⟩ := e.surjective s
    exact ⟨z,(compact C D e θ he z).mp hs,rfl⟩)

def tests (K : CompactExhaustion X) : C.TestSpace K ≃L[ℂ] D.TestSpace K where
  toLinearEquiv := compactEquiv C D e θ he
  continuous_toFun := by
    apply (C.testSpace_continuous_iff K (W := D.TestSpace K)
      (compactEquiv C D e θ he).toLinearMap).mpr
    intro n
    let v := ((smoothEquiv C D e θ he).toContinuousLinearMap.comp
      (C.supported (K n)).subtypeL).codRestrict (D.supported (K n))
      (fun s ↦ (supported C D e θ he (K n) s.val).mpr s.property)
    exact (D.stageInclusion K n).continuous.comp v.continuous
  continuous_invFun := by
    apply (D.testSpace_continuous_iff K (W := C.TestSpace K)
      (compactEquiv C D e θ he).symm.toLinearMap).mpr
    intro n
    let v := ((smoothEquiv C D e θ he).symm.toContinuousLinearMap.comp
      (D.supported (K n)).subtypeL).codRestrict (C.supported (K n))
      (fun s ↦ (supported C D e θ he (K n) (e.symm s.val)).mp
        (by rw [LinearEquiv.apply_symm_apply]; exact s.property))
    exact (C.stageInclusion K n).continuous.comp v.continuous

end Fiberwise

end ANNS.ChapterII.LocalDeRham
