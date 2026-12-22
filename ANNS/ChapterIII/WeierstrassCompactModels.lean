module

public import ANNS.ChapterIII.WeierstrassCompactStep
public import ANNS.ChapterIII.WeierstrassReduction

/-! # Triangulation of entire compact semianalytic pieces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

variable {E X I J : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_model_cells {f : X → E} (hf : IsEmbedding f)
    (hk : IsCompact (range f)) {R : X → X → Prop} {P : E → E → Prop}
    (hp : ∀ x, Rule (f x) P)
    (h1 : ∀ y z, P y z → y ∈ range f → z ∈ range f)
    (h2 : ∀ x y, P (f x) (f y) → R x y) :
    ∃ κ : Type, ∃ T : Triangulation X κ, ∀ {x y}, Shared T x y → R x y := by
  obtain ⟨D,_,hd,ι,T,ht⟩ := compact_rules E _ hk P (by
    rintro _ ⟨x,rfl⟩
    exact hp x)
  let j : X → D := fun x => ⟨f x,hd (mem_range_self x)⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtypeVal hf
  have he : range j = (Subtype.val : D → E) ⁻¹' range f := by
    ext y
    exact ⟨fun ⟨x,h⟩ => ⟨x,congrArg Subtype.val h⟩,fun ⟨x,h⟩ => ⟨x,Subtype.ext h⟩⟩
  have hm : OnFaces T (range j) := by
    rw [he]
    exact ⟨hk.isClosed.preimage continuous_subtypeVal,fun e => h1 _ _ (ht e)⟩
  obtain ⟨U,hu⟩ := hm.embedded_cells hj
  exact ⟨_,U,fun {_ _} e => h2 _ _ (ht (hu e))⟩

variable {C : X → Chart X} {n : ℕ} {S : I → Set X} {O : X → Set X} {M : Set X} {K : J → Set X}

theorem CompactSemianalytic.rule {A : Set (H n)} (h : CompactSemianalytic A) (x : H n) :
    Rule x (fun y z => y ∈ A ↔ z ∈ A) := h.2 x

theorem compact_semianalytic_cells [Finite I] {A : Set (H n)} {B : I → Set (H n)}
    (h : CompactSemianalytic A) (hb : ∀ i, CompactSemianalytic (B i)) :
    ∃ κ : Type, ∃ T : Triangulation A κ, ∀ i, OnFaces T (Subtype.val ⁻¹' B i) := by
  have hk : IsCompact (range (Subtype.val : A → H n)) := by
    rw [Subtype.range_val]
    exact h.1
  let R (x y : A) := ∀ i, x.val ∈ B i ↔ y.val ∈ B i
  let P (x y : H n) := (x ∈ A ↔ y ∈ A) ∧ ∀ i, x ∈ B i ↔ y ∈ B i
  have hp (x) : Rule x P :=
    (h.rule x).and (Rule.all (P := fun i y z => y ∈ B i ↔ z ∈ B i) (fun i => (hb i).rule x))
  obtain ⟨κ,T,ht⟩ := compact_model_cells (f := (Subtype.val : A → H n))
    (R := R) (P := P) IsEmbedding.subtypeVal hk (fun x => hp x.val)
    (by rw [Subtype.range_val]; exact fun _ _ e => e.1.mp) (fun _ _ e => e.2)
  exact ⟨κ,T,fun i => ⟨(hb i).1.isClosed.preimage continuous_subtypeVal,fun e => (ht e i).mp⟩⟩

theorem Models.cells [Finite I] {A : Set X} {f : A → H n} (h : Models C A n f)
    (hs : ∀ i, IsClosed (S i)) (ha : ∀ i, Semianalytic C (S i)) :
    ∃ κ : Type, ∃ T : Triangulation A κ, ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  obtain ⟨κ,T,ht⟩ := compact_semianalytic_cells (B := fun i => inModel f (S i))
    h.2.1 (fun i => h.2.2 _ (hs i) (ha i))
  exact ⟨κ,along h.1.isEmbedding.toHomeomorph T,fun i => h.pull (ht i)⟩

theorem CompactPieces.cells [Finite I] (h : CompactPieces C O K M) (ha : RealAtlas C n)
    (hs : ∀ i, IsClosed (S i)) (hp : ∀ i, Semianalytic C (S i)) :
    ∃ (ι : J → Type) (T : ∀ j, Triangulation (K j) (ι j)), ∀ j,
      Finite (T j).Vertex ∧ Finite (T j).complex.faces ∧
      OnFaces (T j) (Subtype.val ⁻¹' M) ∧ ∀ i, OnFaces (T j) (Subtype.val ⁻¹' S i) := by
  obtain ⟨f,hf⟩ := h.models ha
  let F : Option I → Set X := fun i => Option.elim i M S
  have hc : ∀ i, IsClosed (F i) := by
    rintro (_ | i)
    · exact h.closed
    exact hs i
  have hm : ∀ i, Semianalytic C (F i) := by
    rintro (_ | i)
    · exact h.junction
    exact hp i
  choose ι T ht using fun j => (hf j).cells hc hm
  refine ⟨ι,T,?_⟩
  intro j
  let _ := isCompact_iff_compactSpace.mp (h.compact j)
  exact ⟨(T j).finite_vertices,(T j).finite_faces,ht j none,fun i => ht j (some i)⟩

variable [T2Space X]

theorem CompactPieces.junction_only [Finite I] (h : CompactPieces C O K M)
    (ha : RealAtlas C n) (hs : ∀ i, IsClosed (S i)) (hp : ∀ i, Semianalytic C (S i)) :
    ∃ (P : Type) (L : P → Set M), LocallyFinite L ∧ (∀ p, IsCompact (L p)) ∧
      ∀ (κ : Type) (W : Triangulation M κ), (∀ p, OnFaces W (L p)) →
        ∃ c : CWComplex (univ : Set X), letI := c
          Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (S i) := by
  obtain ⟨ι,T,ht⟩ := h.cells ha hs hp
  obtain ⟨P,L,hl,hc,hg⟩ := Relative.junction_reduction h.localFinite h.cover h.compact h.closed
    h.overlap T (fun j => (ht j).2.2.1)
  refine ⟨P,L,hl,hc,?_⟩
  intro κ W hw
  obtain ⟨R,_,hR⟩ := hg κ W hw
  exact ⟨complex R,⟨structureOf R⟩,fun i => (hR (S i) (fun j => (ht j).2.2.2 i)).adapted⟩

theorem real_zero_junction [Finite I] [SecondCountableTopology X]
    (ha : RealAtlas C n) (hs : ∀ i, RealZero C (S i)) (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (K : J → Set X) (M : Set X), CompactPieces C O K M ∧
      ∃ (P : Type) (L : P → Set M), LocallyFinite L ∧ (∀ p, IsCompact (L p)) ∧
        ∀ (κ : Type) (W : Triangulation M κ), (∀ p, OnFaces W (L p)) →
          ∃ c : CWComplex (univ : Set X), letI := c
            Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (S i) := by
  obtain ⟨J,t,K,M,h⟩ := compact_pieces ha ho
  exact ⟨J,t,K,M,h,h.junction_only ha (fun i => realZero_closed ha.2.1 (hs i))
    (fun i => semianalytic_zero (hs i))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
