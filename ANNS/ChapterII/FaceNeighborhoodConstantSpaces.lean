module

public import ANNS.ChapterII.FaceNeighborhoodUses
public import ANNS.ChapterII.CechSectionDimensions

/-! # ANNS II.3.118. Finite-dimensional constant coefficients on all good stages. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)
open Comparison.Trace
attribute [local instance] OrderedCech.has_ext
variable {F : AbSheaf X}
open FrechetCech FrechetCech.Sequence
variable (G : Type u) [AddCommGroup G] [Module ℂ G]


def constantScalars (X : TopCat.{u}) : Scalars (GX X G) where
  modC U := by
    let c : SMul ℂ (S (GX X G).obj U) :=
      ⟨fun z x ↦ ⟨z • x.val,x.property.comp (fun g ↦ z • g)⟩⟩
    let f : S (GX X G).obj U →+ (U → G) := ⟨⟨fun x ↦ x.val,rfl⟩,fun _ _ ↦ rfl⟩
    exact Function.Injective.module ℂ f (fun _ _ e ↦ Subtype.ext e) (fun _ _ ↦ rfl)
  smul := fun _ _ _ ↦ rfl

def constantAt {V : Opens X} (x : V) :
    letI := (constantScalars G X).spaces
    S (GX X G).obj V →ₗ[ℂ] G :=
  letI := (constantScalars G X).spaces
  { toFun := fun f ↦ f.val x
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

variable [FiniteDimensional ℂ G]

theorem constant_finite : (constantScalars G X).FiniteOnContractibles := by
  intro V h
  let := (constantScalars G X).spaces
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  apply FiniteDimensional.of_injective (constantAt G x)
  intro a b e
  apply Subtype.ext
  funext y
  exact ((IsLocallyConstant.apply_eq_of_preconnectedSpace (f := a.val) a.property y x).trans
    e).trans (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := b.val) b.property x y)

theorem constant_quotient (P : GoodFamily Z) (q : ℕ) :
    letI := (constantScalars G X).spaces
    FiniteDimensional ℂ (Q (GX X G) P.U q) ∧ T2Space (Q (GX X G) P.U q) ∧
    letI := ANNS.Frechet.quotientUniformity (Bc (GX X G) P.U q)
    Frechet (Q (GX X G) P.U q) := by
  have := P.finite
  let v := constantScalars G X
  have h := constant_finite (X := X) G
  exact ⟨v.quotient_finite h P.good q,v.hausdorff h P.good q,v.finite_frechet h P.good q⟩

end ANNS.ChapterII.FaceNeighborhood
