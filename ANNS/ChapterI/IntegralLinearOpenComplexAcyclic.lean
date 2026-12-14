module

public import ANNS.ChapterI.IntegralLinearOpenComplexComparison

/-! # A locally acyclic complex with exact augmented rows is globally acyclic

This is the zero-object case of the Cech double-complex comparison. All
degrees, including zero, are proved from the actual kernel/image quotients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.Integral.GradedSubcomplex

variable {V : Type*} [AddCommGroup V] {d : V →ₗ[ℤ] V}
    (S : GradedSubcomplex d) (hd : ∀ x,d (d x)=0)

theorem cohomology_subsingleton_of_space (q : ℤ) [Subsingleton (S.space q)] :
    Subsingleton (S.Cohomology hd q) := by
  let : Subsingleton (S.cycles q) := ⟨fun x y ↦ Subtype.ext (congrArg (fun z : S.space q ↦ z.val)
    (Subsingleton.elim (⟨x.val,x.property.1⟩ : S.space q) ⟨y.val,y.property.1⟩))⟩
  infer_instance

end ANNS.Integral.GradedSubcomplex

namespace ANNS.Integral.LinearOpenComplex
open NativeCechForms ANNS.Integral.LinearOpenPresheaf
universe u v w

variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M)
    (δ : ∀ q,Hom (K q) (K (q+1)))
    (hδ : ∀ q W x,(δ (q+1)).component W ((δ q).component W x)=0)
    {ι : Type w} (U : ι → Opens M)

theorem axis_subsingleton_of_local_zero
    (h : ∀ p (t : Fin (p+1) → ι),Subsingleton
      (NonnegativeCohomology.Cohomology (fun j ↦ (δ j).component (intersection U t))
        (fun j ↦ hδ j (intersection U t)) 0)) (p : ℕ) :
    Subsingleton (((signedDiagram K δ hδ U).vertical p 0).ker) := by
  constructor
  intro x y
  apply Subtype.ext
  funext t
  let := h p t
  let : Subsingleton (NonnegativeCohomology.cycles (fun j ↦ (δ j).component (intersection U t)) 0) :=
    (NonnegativeCohomology.zeroEquiv (fun j ↦ (δ j).component (intersection U t))
      (fun j ↦ hδ j (intersection U t))).symm.injective.subsingleton
  exact congrArg Subtype.val (Subsingleton.elim
    (axisComponent K δ hδ U p x t) (axisComponent K δ hδ U p y t))

theorem globally_acyclic_of_locally_acyclic
    (hA : ∀ q,(K q).AugmentationExact U) (hR : ∀ q,(K q).RowsExact U)
    (h : ∀ p (t : Fin (p+1) → ι) q,Subsingleton
      (NonnegativeCohomology.Cohomology (fun j ↦ (δ j).component (intersection U t))
        (fun j ↦ hδ j (intersection U t)) q)) (q : ℕ) :
    Subsingleton (NonnegativeCohomology.Cohomology (fun j ↦ (δ j).component (ambient U))
      (fun j ↦ hδ j (ambient U)) q) := by
  let D := signedDiagram K δ hδ U
  let : Subsingleton ((D.vertical q 0).ker) :=
    axis_subsingleton_of_local_zero K δ hδ U (fun p t ↦ h p t 0) q
  let : Subsingleton (D.edge.space q) := (D.edgeSpaceEquiv q).injective.subsingleton
  let : Subsingleton (D.edge.Cohomology D.d_square q) :=
    D.edge.cohomology_subsingleton_of_space D.d_square q
  let : Subsingleton (D.total.Cohomology D.d_square q) :=
    (D.edgeComparisonEquiv (signedDiagram_columns_of_local K δ hδ U (fun p t k ↦ h p t (k+1))) q).symm.injective.subsingleton
  exact (globalTotalEquiv K δ hδ U hA hR q).injective.subsingleton

end ANNS.Integral.LinearOpenComplex
