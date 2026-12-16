module

public import Oka.SteinFactorFrame
public import Oka.ProductPairing

/-! Transport of the Stein axioms by an isomorphism and the direct product of two Stein spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]


open Stein.Open Cartesian

theorem stein_homeo {e : X ≃ₜ Y} (c : Chart A B e) (h : IsStein B) : IsStein A := by
  apply c.stein h
  intro K hK
  have H := h.convex _ (hK.image e.continuous)
  apply (H.image e.symm.continuous).of_isClosed_subset (A.hull_closed K)
  intro x hx
  exact ⟨e x,hull_maps c.globals hx,e.symm_apply_apply x⟩

theorem stein_of_top (h : SteinOpen A ⊤) : IsStein A := by
  let P : Opens X := ⊤
  let e : X ≃ₜ P := (Homeomorph.Set.univ X).symm
  have c : Chart A (onOpen A P) e := by
    refine ⟨e.isOpenEmbedding,?_,?_⟩
    · intro U V hv t
      let i : U ≤ up P V := fun x hx => (up_mem P (e x)).mpr (hv hx)
      exact ⟨ρ A.R i t,fun x _ => A.res i x t⟩
    · intro U t
      refine ⟨down P U,ρ A.R (Open.cut P U) t,?_,fun x hx => ?_⟩
      · ext x
        exact ⟨fun h => ⟨x.val,h,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact hy⟩
      · exact (A.res (Open.cut P U) ⟨x.val,(up_mem P (e x)).mpr hx⟩ t).symm
  exact stein_homeo c h

theorem stein_product (a : Atlas A) (b : Atlas B) (h : IsStein A) (k : IsStein B) :
    IsStein (product a b) := by
  have whole (X : Type) [TopologicalSpace X] (A : Functions X) (h : IsStein A) :
      SteinOpen A ⊤ := by
    let P : Opens X := ⊤
    let e : P ≃ₜ X := Homeomorph.Set.univ X
    have c : Chart (onOpen A P) A e := by
      refine ⟨e.isOpenEmbedding,?_,?_⟩
      · intro V U hv t
        let i : up P V ≤ U := by rintro _ ⟨x,hx,rfl⟩; exact hv hx
        exact ⟨ρ A.R i t,fun x _ => A.res i ⟨x.val.val,(up_mem P x.val).mpr x.property⟩ t⟩
      · intro U t
        exact ⟨up P U,t,rfl,fun _ _ => rfl⟩
    exact stein_homeo c h
  have e : box (⊤ : Opens X) (⊤ : Opens Y) = ⊤ := by
    ext x
    exact iff_of_true ⟨trivial,trivial⟩ trivial
  apply stein_of_top
  rw [← e]
  exact box_stein a b (whole X A h) (whole Y B k)
end Oka.Grauert.SteinFactor
