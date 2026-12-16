module

public import ANNS.ChapterII.LocalDRRealChanged

/-! # ANNS II.3.65, II.3.73. Compute the derived boundary directly on concrete representative complexes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Realized

open OrderedCech (AbSheaf)
open HomologicalComplex ResolutionCycles SheafModules NonnegativeCohomology
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69 OrderedCech.Comparison.enough
variable {X : TopCat.{0}} {S : ShortComplex (AbSheaf X)}
    {K : ShortComplex (CochainComplex (AbSheaf X) ℕ)}
    {T : AbSheaf X ⥤ AddCommGrpCat.{0}} [T.Additive] [PreservesFiniteLimits T]
    (hS : S.ShortExact) (a : S ⟶ (ResolutionRow.columns K).X 0)
    (r₁ : IsAcyclicResolution T K.X₁ a.τ₁)
    (r₂ : IsAcyclicResolution T K.X₂ a.τ₂)
    (r₃ : IsAcyclicResolution T K.X₃ a.τ₃)
    {C₁ : ℕ → Type} [∀ n, AddCommGroup (C₁ n)] [∀ n, Module ℂ (C₁ n)]
    {δ₁ : ∀ n, C₁ n →ₗ[ℂ] C₁ (n+1)} (s₁ : ∀ n x, δ₁ (n+1) (δ₁ n x) = 0)
    (i₁ : applied forgetℂ (complex δ₁ s₁) ≅ applied T K.X₁)
    {C₂ : ℕ → Type} [∀ n, AddCommGroup (C₂ n)] [∀ n, Module ℂ (C₂ n)]
    {δ₂ : ∀ n, C₂ n →ₗ[ℂ] C₂ (n+1)} (s₂ : ∀ n x, δ₂ (n+1) (δ₂ n x) = 0)
    (i₂ : applied forgetℂ (complex δ₂ s₂) ≅ applied T K.X₂)
    {C₃ : ℕ → Type} [∀ n, AddCommGroup (C₃ n)] [∀ n, Module ℂ (C₃ n)]
    {δ₃ : ∀ n, C₃ n →ₗ[ℂ] C₃ (n+1)} (s₃ : ∀ n x, δ₃ (n+1) (δ₃ n x) = 0)
    (i₃ : applied forgetℂ (complex δ₃ s₃) ≅ applied T K.X₃)

include hS r₂ in
theorem compared_lift (q : ℕ) (c : cycles δ₃ q) (b : C₂ q)
    (hb : T.map (K.g.f q) (i₂.hom.f q b) = i₃.hom.f q c.val)
    (u : cycles δ₁ (q+1))
    (hu : T.map (K.f.f (q+1)) (i₁.hom.f (q+1) u.val) = i₂.hom.f (q+1) (δ₂ q b))
    (x : (T.rightDerived q).obj S.X₃)
    (hx : comparison r₃ s₃ i₃ q x = classOf δ₃ s₃ q c) :
    comparison r₁ s₁ i₁ (q+1) (derivedBoundary T hS q x) = classOf δ₁ s₁ (q+1) u := by
  apply (comparison_iff r₁ s₁ i₁ _ _ u).mpr
  refine ResolutionRow.boundary_lift T hS a r₁ r₂ r₃ q _ (mapped_closed s₃ i₃ q c)
    _ hb _ ?_ (mapped_closed s₁ i₁ (q+1) u) x ((comparison_iff r₃ s₃ i₃ q x c).mp hx)
  refine hu.trans ?_
  rw [← AddCommGrpCat.comp_apply,i₂.hom.comm,AddCommGrpCat.comp_apply]
  apply congrArg (i₂.hom.f (q+1))
  change δ₂ q b = (complex δ₂ s₂).d q (q+1) b
  simp [complex]

end ANNS.ChapterII.LocalDeRham.Realized
