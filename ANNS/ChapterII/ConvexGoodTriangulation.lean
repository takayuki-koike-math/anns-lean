module

public import ANNS.ChapterII.ConvexGoodContraction
public import ANNS.ChapterI.LineMetrizable

/-! # II.3.81. Good covers are cofinal on every open set of a triangulated space

The contraction of the barycentric regions supplies all finite intersections
at once. In particular, every open subset of a realization has cofinal good
covers. Local finiteness is used only to obtain metrizability.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open ANNS.SimplicialStars

theorem goodRefinements_of_basis {B : Type v} [TopologicalSpace B]
    {f : X → B} (hf : Topology.IsOpenEmbedding f) (cell : B → ℕ → Set B)
    (ho : ∀ x m, IsOpen (cell x m)) (hc : ∀ x m, x ∈ cell x m)
    (hb : ∀ x {A : Set B}, IsOpen A → x ∈ A → ∃ m, cell x m ⊆ A)
    (hg : ∀ (n : ℕ) (x : Fin (n+1) → B) (m : Fin (n+1) → ℕ),
      (⋂ j, cell (x j) (m j)).Nonempty → ContractibleSpace (⋂ j, cell (x j) (m j))) :
    GoodRefinements X := by
  classical
  intro D
  have hx (x : X) : ∃ (i : D.members) (m : ℕ), cell (f x) m ⊆ f '' sets D.family i := by
    obtain ⟨A,ha,h⟩ := D.covers x
    exact ⟨⟨A,ha⟩,hb _ (hf.isOpenMap _ A.isOpen) ⟨x,h,rfl⟩⟩
  choose i m hi using hx
  let V : X → Opens X := fun x ↦ ⟨f ⁻¹' cell (f x) (m x),(ho _ _).preimage hf.continuous⟩
  have he (x : X) : f '' sets V x = cell (f x) (m x) :=
    Set.image_preimage_eq_of_subset ((hi x).trans (Set.image_subset_range _ _))
  refine ⟨X,V,top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hc _ _⟩),?_,⟨⟨i,?_⟩⟩⟩
  · intro n t ht
    apply (hf.isEmbedding.homeomorphImage _).contractibleSpace_iff.mpr
    have h := ht.image f
    rw [hf.injective.injOn.image_iInter_eq] at h ⊢
    have eq : (⋂ i, f '' sets V (t i)) = ⋂ i, cell (f (t i)) (m (t i)) :=
      congrArg Set.iInter (funext (fun i ↦ he (t i)))
    rw [eq] at h ⊢
    exact hg n (f ∘ t) (m ∘ t) h
  · intro x y hy
    obtain ⟨z,hz,e⟩ := hi x hy
    exact hf.injective e ▸ hz

theorem goodRefinements_of_realization {K : PreAbstractSimplicialComplex ι}
    {f : X → realization K} (hf : Topology.IsOpenEmbedding f) : GoodRefinements X :=
  goodRefinements_of_basis hf Barycentric.cell Barycentric.isOpen_cell Barycentric.mem_cell
    Barycentric.cell_basis (fun _ x m ↦ Barycentric.intersection_contractible x m)

theorem goodRefinements_of_triangulation (T : Triangulation X ι) :
    GoodRefinements X :=
  goodRefinements_of_realization T.homeomorph.isOpenEmbedding

theorem goodRefinements_of_triangulation_open (T : Triangulation X ι) (W : Opens X) :
    GoodRefinements (TopCat.of (W : Set X)) :=
  goodRefinements_of_realization (X := TopCat.of (W : Set X))
    (T.homeomorph.isOpenEmbedding.comp W.isOpen.isOpenEmbedding_subtypeVal)

theorem goodRefinements_of_triangulable_open (h : Triangulable X) (W : Opens X) :
    GoodRefinements (TopCat.of (W : Set X)) := by
  obtain ⟨_,⟨T⟩⟩ := h
  exact goodRefinements_of_triangulation_open T W

theorem triangulated_open_positive (T : Triangulation X ι) (W : Opens X)
    [ContractibleSpace (TopCat.of (W : Set X))] (G : Type u) [AddCommGroup G] (hn : n ≠ 0) :
    Subsingleton (Hs (GX (TopCat.of (W : Set X)) G) n) := by
  let : MetrizableSpace X := ANNS.LineClass.metric_of_triangulation T
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact sheaf_positive (goodRefinements_of_triangulation_open T W) G hn

end ANNS.ChapterII.OrderedCech.TopologicalComparison
