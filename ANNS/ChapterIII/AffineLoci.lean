module

public import ANNS.ChapterIII.AffineFlats

/-! # Open domains with a locally finite arrangement of affine flats -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open ComplexGeometry.AnalyticGeometry

variable {X I : Type} [TopologicalSpace X] {e : X → E}
    {F : J → Set E} {S B : Set X} {Z : I → Set X}

/-- Membership is determined by the given incidence tests. -/
def Detected {E X : Type} (F : J → Set E) (e : X → E) (S : Set X) : Prop :=
  ∀ {x y}, (∀ j, e x ∈ F j ↔ e y ∈ F j) → x ∈ S → y ∈ S

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] in
theorem Detected.test (j : J) : Detected F e (e ⁻¹' F j) := fun h => (h j).mp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] in
theorem Detected.top : Detected F e univ := fun _ _ => mem_univ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] in
theorem Detected.union (h : Detected F e S) (k : Detected F e B) : Detected F e (S ∪ B) :=
  fun he => Or.imp (h he) (k he)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] in
theorem Detected.inter (h : Detected F e S) (k : Detected F e B) : Detected F e (S ∩ B) :=
  fun he hx => ⟨h he hx.1,k he hx.2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] in
theorem Detected.iUnion (h : ∀ j, Detected F e (Z j)) : Detected F e (⋃ j, Z j) := by
  intro x y he hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨j,h j he hj⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] in
theorem Detected.iInter (h : ∀ j, Detected F e (Z j)) : Detected F e (⋂ j, Z j) :=
  fun he hx => mem_iInter.mpr fun j => h j he (mem_iInter.mp hx j)

variable [FiniteDimensional ℝ E]

theorem flat_cells (he : IsOpenEmbedding e) (hf : ∀ i, Flat (F i)) (hl : LocallyFinite F) :
    ∃ κ : Type, ∃ T : Triangulation X κ,
      ∀ S, IsClosed S → Detected F e S → OnFaces T S := by
  obtain ⟨_,f,b,hf,hb⟩ := Flats.walls hf hl
  obtain ⟨_,U,hu⟩ := open_affine_signs hf he.isOpen_range
  let d := he.isEmbedding.toHomeomorph
  exact ⟨_,along d U,fun _ hs ht => ⟨hs,fun {x y} h => ht (hb (e x) (e y)
    (hu (x := d x) (y := d y) h))⟩⟩

theorem flat_family {m : ℕ} {Z : Fin m → Set X} (he : IsOpenEmbedding e)
    (hf : ∀ i, Flat (F i)) (hl : LocallyFinite F)
    (hs : IsClosed S) (ha : Detected F e S)
    (hz : ∀ j, IsClosed (Z j)) (hb : ∀ j, Detected F e (Z j)) (hm : ∀ j, Z j ⊆ S) :
    Triangulates S Z := by
  let := he.isEmbedding.t2Space
  obtain ⟨_,T,ht⟩ := flat_cells he hf hl
  exact (ht _ hs ha).triangulates (fun j => ht _ (hz j) (hb j)) hm

theorem Flat.closed {S : Set E} (h : Flat S) : IsClosed S := by
  obtain ⟨_,f,b,he,_⟩ := h.equations
  have hz : S = ⋂ i, {x | f i x + b i = 0} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq]
    exact he x
  rw [hz]
  exact isClosed_iInter fun i => isClosed_eq ((f i).continuous.add continuous_const) continuous_const

theorem flat_arrangement {m : ℕ} {F : Fin m → Set E} (he : IsOpenEmbedding e)
    (hf : ∀ j, Flat (F j)) : Triangulates (univ : Set X) (fun j => e ⁻¹' F j) :=
  flat_family he hf (locallyFinite_of_finite _) isClosed_univ Detected.top
    (fun j => (hf j).closed.preimage he.continuous) (fun j => Detected.test j)
    (fun _ => subset_univ _)

end ANNS.ChapterIII.Triangulations
