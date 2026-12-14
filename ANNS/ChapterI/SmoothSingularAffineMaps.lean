module

public import ANNS.ChapterI.SmoothSingularSimplices
public import ANNS.ChapterI.SimplexAffineCoordinates

/-! # Affine precomposition of the actual smooth singular simplices

Smoothness is proved on the inverse image of the chosen extension
neighborhood. The resulting simplex depends only on the actual map on the
closed simplex, including arbitrary face and degeneracy parameters.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function
open scoped ContDiff Manifold

namespace ANNS.SmoothSingular
open SimplexCurrents ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {m n : ℕ}

def affineExtension (σ : NearSimplex E M n) (v : Fin (m+1) → simplex n) : NearSimplex E M m where
  map := σ.map ∘ affineMap v
  neighborhood := affineMap v ⁻¹' σ.neighborhood
  isOpen := σ.isOpen.preimage (affineMap_smooth v).continuous
  contains := fun _ hx ↦ σ.contains (affineMap_mem v hx)
  smooth := σ.smooth.comp (affineMap_smooth v).contMDiff.contMDiffOn (fun _ hx ↦ hx)

def affinePrecompose (σ : Simplex E M n) (v : Fin (m+1) → simplex n) : Simplex E M m :=
  ⟨fun x ↦ σ.val (affineSimplex v x),affineExtension (extension σ) v,
    fun x ↦ extension_apply σ (affineSimplex v x)⟩

theorem affinePrecompose_apply (σ : Simplex E M n) (v : Fin (m+1) → simplex n) (x : simplex m) :
    (affinePrecompose σ v).val x=σ.val (affineSimplex v x) := rfl

def precompose (σ : Simplex E M n) (f : Fin (m+1) → Fin (n+1)) : Simplex E M m :=
  affinePrecompose σ (fun i ↦ vertex n (f i))

theorem precompose_apply (σ : Simplex E M n) (f : Fin (m+1) → Fin (n+1)) (x : simplex m) :
    (precompose σ f).val x=σ.val ⟨parameterMap f x.val,parameterMap_mem f x.property⟩ := rfl

end ANNS.SmoothSingular
