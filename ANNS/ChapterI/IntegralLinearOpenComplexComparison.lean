module

public import ANNS.ChapterI.IntegralLinearOpenComplexMaps
public import ANNS.ChapterI.IntegralFirstQuadrantMapComparison
public import ANNS.ChapterI.IntegralNonnegativeCohomologyExactness

/-! # Actual global comparison from local resolutions on an arbitrary cover

Positive local cohomology vanishes, while the actual local map is bijective
in degree zero. The proved Cech row and column arguments then imply that the
actual global map is bijective in every degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.Integral.LinearOpenComplex
open NativeCechForms ANNS.Integral.LinearOpenPresheaf

theorem neg_one_pow_smul_eq_zero {A : Type*} [AddCommGroup A] (p : ℕ) (a : A)
    (h : (-1 : ℤ)^p • a=0) : a=0 := by
  have hh := congrArg (fun b : A ↦ (-1 : ℤ)^p • b) h
  simpa only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_zero] using hh

universe u v v' w
variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M)
    (δ : ∀ q,Hom (K q) (K (q+1)))
    (hδ : ∀ q W x,(δ (q+1)).component W ((δ q).component W x)=0)
    {ι : Type w} (U : ι → Opens M)

def LocallyExact : Prop := ∀ p (t : Fin (p+1) → ι) q,
  Subsingleton (NonnegativeCohomology.Cohomology (fun j ↦ (δ j).component (intersection U t))
    (fun j ↦ hδ j (intersection U t)) (q+1))

theorem signedDiagram_columns_of_local (h : LocallyExact K δ hδ U) :
    (signedDiagram K δ hδ U).ColumnsExact := by
  intro p q c hc
  have hscaled : (-1 : ℤ)^p • differential K δ U p (q+1) c=0 := hc
  have hclosed : differential K δ U p (q+1) c=0 :=
    neg_one_pow_smul_eq_zero p _ hscaled
  have H : ∀ t : Fin (p+1) → ι,∃ b : (K q).obj (intersection U t),
      (δ q).component (intersection U t) b=c t := by
    intro t
    let := h p t q
    exact NonnegativeCohomology.primitive_of_subsingleton
      (fun j ↦ (δ j).component (intersection U t)) (fun j ↦ hδ j (intersection U t)) q
      (c t) (congrFun hclosed t)
  choose b hb using H
  refine ⟨(-1 : ℤ)^p • b,?_⟩
  change (-1 : ℤ)^p • differential K δ U p q ((-1 : ℤ)^p • b)=c
  rw [map_smul,show differential K δ U p q b=c from funext hb,smul_smul,← mul_pow]
  simp

def axisComponent (p : ℕ) (x : ((signedDiagram K δ hδ U).vertical p 0).ker)
    (t : Fin (p+1) → ι) :
    NonnegativeCohomology.cycles (fun j ↦ (δ j).component (intersection U t)) 0 := by
  refine ⟨x.val t,?_⟩
  have hscaled : (-1 : ℤ)^p • differential K δ U p 0 x.val=0 := x.property
  have hh : differential K δ U p 0 x.val=0 :=
    neg_one_pow_smul_eq_zero p _ hscaled
  exact congrFun hh t

variable (L : ℕ → LinearOpenPresheaf.{u,v'} M)
    (ε : ∀ q,Hom (L q) (L (q+1)))
    (hε : ∀ q W x,(ε (q+1)).component W ((ε q).component W x)=0)
    (f : ∀ q,Hom (K q) (L q))
    (hf : ∀ q W x,(f (q+1)).component W ((δ q).component W x)=
      (ε q).component W ((f q).component W x))

def localMap (W : Opens M) (q : ℕ) :=
  NonnegativeCohomology.cohomologyMap (fun j ↦ (δ j).component W) (fun j ↦ hδ j W)
    (fun j ↦ (ε j).component W) (fun j ↦ hε j W)
    (fun j ↦ (f j).component W) (fun j ↦ hf j W) q

theorem diagram_axis_bijective
    (h : ∀ p (t : Fin (p+1) → ι),Bijective (localMap K δ hδ L ε hε f hf (intersection U t) 0))
    (p : ℕ) : Bijective ((diagramHom K L δ ε hδ hε f hf U).axisMap p) := by
  have H (t : Fin (p+1) → ι) := NonnegativeCohomology.cyclesMap_zero_bijective
    (fun j ↦ (δ j).component (intersection U t)) (fun j ↦ hδ j (intersection U t))
    (fun j ↦ (ε j).component (intersection U t)) (fun j ↦ hε j (intersection U t))
    (fun j ↦ (f j).component (intersection U t)) (fun j ↦ hf j (intersection U t)) (h p t)
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext t
    have he := congrArg (fun z ↦ z.val t) hxy
    exact congrArg Subtype.val ((H t).1
      (show NonnegativeCohomology.cyclesMap _ _ _ _ 0 (axisComponent K δ hδ U p x t)=
        NonnegativeCohomology.cyclesMap _ _ _ _ 0 (axisComponent K δ hδ U p y t) from Subtype.ext he))
  · intro y
    have Hs : ∀ t : Fin (p+1) → ι,∃ x : NonnegativeCohomology.cycles
        (fun j ↦ (δ j).component (intersection U t)) 0,
        (f 0).component (intersection U t) x.val=y.val t := by
      intro t
      obtain ⟨x,hx⟩ := (H t).2 (axisComponent L ε hε U p y t)
      exact ⟨x,congrArg Subtype.val hx⟩
    choose x hx using Hs
    have hclosed : differential K δ U p 0 (fun t ↦ (x t).val)=0 := by
      funext t
      exact (x t).property
    refine ⟨⟨fun t ↦ (x t).val,?_⟩,?_⟩
    · change (-1 : ℤ)^p • differential K δ U p 0 (fun t ↦ (x t).val)=0
      rw [hclosed,smul_zero]
    · apply Subtype.ext
      exact funext hx

theorem totalMap_bijective_of_local (hK : LocallyExact K δ hδ U) (hL : LocallyExact L ε hε U)
    (h : ∀ p (t : Fin (p+1) → ι),Bijective (localMap K δ hδ L ε hε f hf (intersection U t) 0))
    (q : ℕ) : Bijective ((diagramHom K L δ ε hδ hε f hf U).totalMap q) :=
  (diagramHom K L δ ε hδ hε f hf U).totalMap_bijective
    (signedDiagram_columns_of_local K δ hδ U hK) (signedDiagram_columns_of_local L ε hε U hL)
    (diagram_axis_bijective K δ hδ U L ε hε f hf h) q

end ANNS.Integral.LinearOpenComplex
