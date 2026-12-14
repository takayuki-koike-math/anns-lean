module

public import ANNS.ChapterI.SmoothSingularAffineMaps

/-! # Smooth singular simplices as an actual ordinary singular subcomplex

The inclusion is injective on actual maps, and the smooth simplices are
closed under every simplicial operator. No smoothing or homology comparison
is assumed. The standard and integration-simplex coordinates are explicit.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function CategoryTheory Convexity
open scoped ContDiff Manifold Simplicial

namespace ANNS.SmoothSingular
open SimplexCurrents SmallSingular

universe u v
variable {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

def ordinary (σ : Simplex E M n) : (singular M) _⦋n⦌ :=
  ULift.up (TopCat.ofHom ⟨fun x ↦ σ.val (fromStandard n x.down),
    (continuous σ).comp ((continuous_fromStandard n).comp continuous_uliftDown)⟩)

theorem ordinary_apply (σ : Simplex E M n) (x : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (ordinary σ).down.hom x=σ.val (fromStandard n x.down) := rfl

theorem ordinary_injective : Injective (ordinary (E := E) (M := M) (n := n)) := by
  intro σ τ h
  apply Subtype.ext
  funext x
  have hx := congrArg (fun s : (singular M) _⦋n⦌ ↦ s.down.hom (ULift.up (toStandard n x))) h
  change σ.val (fromStandard n (toStandard n x))=τ.val (fromStandard n (toStandard n x)) at hx
  simpa only [fromStandard_toStandard] using hx

theorem ordinary_precompose {m : ℕ} (σ : Simplex E M n) (f : Fin (m+1) → Fin (n+1))
    (x : SimplexCategory.toTop.{u}.obj ⦋m⦌) :
    (ordinary (precompose σ f)).down.hom x=(ordinary σ).down.hom (ULift.up (x.down.map f)) := by
  rw [ordinary_apply,precompose_apply,ordinary_apply]
  apply congrArg σ.val
  apply Subtype.ext
  exact parameterMap_standard f x.down

def subcomplex (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : (singular M).Subcomplex where
  obj a := Set.range (ordinary (E := E) (M := M) (n := a.unop.len))
  map f _ hs := by
    obtain ⟨σ,rfl⟩ := hs
    refine ⟨precompose σ f.unop.toOrderHom,?_⟩
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact ordinary_precompose σ f.unop.toOrderHom x

abbrev simplicial (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : SSet.{u} := subcomplex E M

def toSimplicial (σ : Simplex E M n) : (simplicial E M) _⦋n⦌ := ⟨ordinary σ,σ,rfl⟩

def simplexEquiv (n : ℕ) : Simplex E M n ≃ (simplicial E M) _⦋n⦌ where
  toFun := toSimplicial
  invFun := fun s ↦ s.property.choose
  left_inv σ := ordinary_injective (toSimplicial σ).property.choose_spec
  right_inv s := Subtype.ext s.property.choose_spec

theorem inclusion_simplex (σ : Simplex E M n) :
    (subcomplex E M).ι.app _ (toSimplicial σ)=ordinary σ := rfl

end ANNS.SmoothSingular
