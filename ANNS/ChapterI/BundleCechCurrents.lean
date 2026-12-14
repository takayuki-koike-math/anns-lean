module

public import ANNS.ChapterI.BundleCoverGluing
public import ANNS.ChapterI.NativeCechForms

/-! # Actual Cech cochains of native LF currents

The components are continuous duals of the original compact test spaces on
the actual finite intersections. The Cech differential is the alternating
sum of actual current restrictions, constructed through mathlib.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial BigOperators Classical

namespace ANNS.BundleCechCurrents
open BundleOpenCurrent NativeCechForms

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) (U : ι → Opens M)

abbrev Cochain (q : ℕ) := ∀ t : Fin (q+1) → ι,Current C (intersection U t)

def cosimplicial : CosimplicialObject (ModuleCat ℂ) where
  obj n := ModuleCat.of ℂ (Cochain C U n.len)
  map f := ModuleCat.ofHom
    { toFun c := fun t ↦ restriction C (intersection U t) (intersection U (t ∘ f.toOrderHom))
        (intersection_le U f.toOrderHom t) (c (t ∘ f.toOrderHom))
      map_add' a b := by funext t; exact map_add _ _ _
      map_smul' z a := by
        funext t
        change restriction C _ _ _ (z • a (t ∘ f.toOrderHom))=z • restriction C _ _ _ (a (t ∘ f.toOrderHom))
        exact map_smul _ _ _ }
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    apply ContinuousLinearMap.ext
    intro f
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    apply ContinuousLinearMap.ext
    intro f
    rfl

def coboundary (q : ℕ) : Cochain C U q →ₗ[ℂ] Cochain C U (q+1) :=
  (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial C U) q).hom

theorem coboundary_apply (q : ℕ) (c : Cochain C U q) (t : Fin (q+2) → ι) :
    coboundary C U q c t=∑ i : Fin (q+2),(-1 : ℤ)^i.val •
      restriction C (intersection U t) (intersection U (t ∘ i.succAbove))
        (intersection_le U i.succAbove t) (c (t ∘ i.succAbove)) := by
  simp [coboundary,_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CosimplicialObject.δ,cosimplicial]
  rfl

theorem coboundary_square (q : ℕ) :
    (coboundary C U (q+1)).comp (coboundary C U q)=0 :=
  ModuleCat.hom_ext_iff.mp
    (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicial C U) q)

theorem coboundary_apply_test (q : ℕ) (c : Cochain C U q) (t : Fin (q+2) → ι)
    (f : C.OpenTestSpace (intersection U t)) :
    coboundary C U q c t f=∑ i : Fin (q+2),(-1 : ℤ)^i.val •
      c (t ∘ i.succAbove) (C.openInclusion (intersection U t) (intersection U (t ∘ i.succAbove))
        (intersection_le U i.succAbove t) f) := by
  rw [coboundary_apply]
  simp only [sum_apply,smul_apply]
  rfl

theorem cons_intersection_le (q : ℕ) (i : ι) (t : Fin (q+1) → ι) :
    intersection U t ⊓ U i ≤ intersection U (Matrix.vecCons i t) := by
  intro x hx k
  exact Fin.cases hx.2 (fun j ↦ hx.1 j) k

def consTest (q : ℕ) (i : ι) (t : Fin (q+1) → ι) :
    C.OpenTestSpace (intersection U t ⊓ U i) →L[ℂ] C.OpenTestSpace (intersection U (Matrix.vecCons i t)) :=
  C.openInclusion _ _ (cons_intersection_le U q i t)

variable [T2Space M] (P : ManifoldCoverPartition.Partition (E := E) U)

def rowPrimitive (q : ℕ) (c : Cochain C U (q+1)) : Cochain C U q := fun t ↦
  BundleCoverCurrents.weightedSum C U P (intersection U t) (intersection_le_ambient U t)
    (fun i ↦ (c (Matrix.vecCons i t)).comp (consTest C U q i t))

theorem rowPrimitive_finite (q : ℕ) (c : Cochain C U (q+1)) (t : Fin (q+1) → ι)
    (K : Compacts M) (hK : (K : Set M) ⊆ intersection U t)
    (f : C.OpenTestSpace (intersection U t)) (hf : f.val ∈ C.supported K) :
    rowPrimitive C U P q c t f=
      ∑ i ∈ P.active K (hK.trans (intersection_le_ambient U t)),
        c (Matrix.vecCons i t) (consTest C U q i t
          (BundleCoverSplitting.cut C U P (intersection U t) (intersection_le_ambient U t) i f)) :=
  BundleCoverCurrents.weightedSum_finite C U P (intersection U t) (intersection_le_ambient U t) _ K hK f hf

end ANNS.BundleCechCurrents
