module

public import ANNS.ChapterIII.WeierstrassModels

/-! # The two remaining global steps, with explicit domains

The compact pieces and the closed thin junction are constructed without
any input triangulation. The two continuations are conditional: they
do not assert the existence of a triangulation of an entire compact
semianalytic set or a simultaneous refinement on the junction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Set Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying CWBridge ComplexTangent WeierstrassLift.Relative

variable {X J I : Type} [TopologicalSpace X] [T2Space X] {C : X → Chart X}
    {n : ℕ} {S : I → Set X} {O : X → Set X} {M : Set X} {K : J → Set X}

def inModel {A : Set X} (f : A → H n) (B : Set X) : Set (H n) :=
  f '' ((Subtype.val : A → X) ⁻¹' B)

omit [T2Space X] in
theorem Models.pull {A : Set X} {f : A → H n} (h : Models C A n f)
    {ι : Type} {T : Triangulation (range f) ι} {B : Set X}
    (ht : OnFaces T (Subtype.val ⁻¹' inModel f B)) :
    OnFaces (along h.1.isEmbedding.toHomeomorph T) (Subtype.val ⁻¹' B) := by
  let e := h.1.isEmbedding.toHomeomorph
  have he : (Subtype.val : A → X) ⁻¹' B = e ⁻¹' (Subtype.val ⁻¹' inModel f B) := by
    change _ = f ⁻¹' (f '' ((Subtype.val : A → X) ⁻¹' B))
    exact (h.1.injective.preimage_image _).symm
  rw [he]
  exact ⟨ht.closed.preimage e.continuous,fun {x y} hxy =>
    ht.shared (x := e x) (y := e y) hxy⟩

theorem CompactPieces.continue_with (h : CompactPieces C O K M)
    {f : ∀ j, K j → H n} (hf : ∀ j, Models C (K j) n (f j))
    {ι : J → Type} (T : ∀ j, Triangulation (range (f j)) (ι j))
    (hm : ∀ j, OnFaces (T j) (Subtype.val ⁻¹' inModel (f j) M))
    (hs : ∀ j i, OnFaces (T j) (Subtype.val ⁻¹' inModel (f j) (S i))) :
    ∃ (P : Type) (L : P → Set M), LocallyFinite L ∧ (∀ p, IsCompact (L p)) ∧
      ∀ (κ : Type) (W : Triangulation M κ), (∀ p, OnFaces W (L p)) →
        ∃ Λ : Type, ∃ R : Triangulation X Λ, ∀ i, OnFaces R (S i) := by
  let V := fun j => along (hf j).1.isEmbedding.toHomeomorph (T j)
  obtain ⟨P,L,hl,hc,hg⟩ := junction_reduction h.localFinite h.cover h.compact h.closed
    h.overlap V (fun j => (hf j).pull (hm j))
  refine ⟨P,L,hl,hc,?_⟩
  intro κ W hw
  obtain ⟨R,_,hr⟩ := hg κ W hw
  exact ⟨_,R,fun i => hr (S i) (fun j => (hf j).pull (hs j i))⟩

/-- The domains and markings of the compact problems are produced as
conclusions. Both arrows that consume triangulations are explicit. -/
theorem real_zero_reduction [SecondCountableTopology X] (ha : RealAtlas C n)
    (hs : ∀ i, RealZero C (S i)) (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (K : J → Set X) (M : Set X)
      (f : ∀ j, K j → H n), CompactPieces C O K M ∧ (∀ j, Models C (K j) n (f j)) ∧
      (∀ j, CompactSemianalytic (inModel (f j) M)) ∧
      (∀ j i, CompactSemianalytic (inModel (f j) (S i))) ∧
      ∀ (ι : J → Type) (T : ∀ j, Triangulation (range (f j)) (ι j)),
        (∀ j, OnFaces (T j) (Subtype.val ⁻¹' inModel (f j) M)) →
        (∀ j i, OnFaces (T j) (Subtype.val ⁻¹' inModel (f j) (S i))) →
        ∃ (P : Type) (L : P → Set M), LocallyFinite L ∧ (∀ p, IsCompact (L p)) ∧
          ∀ (κ : Type) (W : Triangulation M κ), (∀ p, OnFaces W (L p)) →
            ∃ c : Topology.CWComplex (univ : Set X), letI := c
              Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (S i) := by
  obtain ⟨J,hJ,K,M,h⟩ := compact_pieces ha ho
  obtain ⟨f,hf⟩ := h.models ha
  refine ⟨J,hJ,K,M,f,h,hf,fun j => (hf j).2.2 M h.closed h.junction,
    fun j i => (hf j).2.2 _ (realZero_closed ha.2.1 (hs i)) (semianalytic_zero (hs i)),?_⟩
  intro ι T hm ht
  obtain ⟨P,L,hl,hc,hg⟩ := h.continue_with (S := S) hf T hm ht
  refine ⟨P,L,hl,hc,?_⟩
  intro κ W hw
  obtain ⟨Λ,R,hr⟩ := hg κ W hw
  exact ⟨complex R,⟨structureOf R⟩,fun i => (hr i).adapted⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
