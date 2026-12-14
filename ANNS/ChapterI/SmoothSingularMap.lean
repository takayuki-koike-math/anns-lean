module

public import ANNS.ChapterI.SmoothSingularPostcompose

/-! # The actual simplicial map induced by a smooth manifold map

Its underlying ordinary simplex is literal postcomposition. All
simplicial operators commute, including the degeneracies.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Set TopologicalSpace
open scoped ContDiff Manifold Simplicial

namespace ANNS.SmoothSingular

universe u v w
variable {E : Type v} {V : Type w} {M N : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace V N]
    (f : M → N) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ f)

def postcompose {p : ℕ} (s : Simplex E M p) : Simplex V N p :=
  postcomposeOn (⊤ : Opens M) f hf.contMDiffOn s (fun _ ↦ Set.mem_univ _)

theorem ordinary_postcompose {p : ℕ} (s : Simplex E M p) :
    ordinary (postcompose f hf s)=
      (TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)).app _ (ordinary s) := rfl

theorem postcompose_preserves {p : ℕ} (s : (simplicial E M) _⦋p⦌) :
    (TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)).app _ s.val ∈
      (subcomplex V N).obj (Opposite.op ⦋p⦌) := by
  obtain ⟨σ,hσ⟩ := s.property
  refine ⟨postcompose f hf σ,?_⟩
  rw [ordinary_postcompose,hσ]

def simplicialMap : simplicial E M ⟶ simplicial V N where
  app a := TypeCat.ofHom (fun s ↦
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)).app a s.val,postcompose_preserves f hf s⟩)
  naturality a b g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact congrArg (fun k ↦ k s.val) ((TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)).naturality g)

theorem simplicialMap_simplex {p : ℕ} (s : Simplex E M p) :
    (simplicialMap f hf).app _ (toSimplicial s)=toSimplicial (postcompose f hf s) := rfl

theorem simplicialMap_inclusion :
    simplicialMap f hf ≫ (subcomplex V N).ι=
      (subcomplex E M).ι ≫ TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩) := rfl

end ANNS.SmoothSingular
