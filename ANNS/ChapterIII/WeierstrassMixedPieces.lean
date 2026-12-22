module

public import ANNS.ChapterIII.WeierstrassPolynomialSigns
public import ANNS.ChapterIII.WeierstrassReduction

/-! # Compact chart pieces described by polynomial signs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge


variable {X J I : Type} [TopologicalSpace X] [T2Space X] {C : X → Chart X}
    {n : ℕ} {S : I → Set X} {O : X → Set X} {M : Set X} {K : J → Set X}

omit [T2Space X] in
theorem model_poly_cells [Finite I] {A : Set X} {f : A → H n}
    (h : Models C A n f) (hr : PolyDescription id (range f))
    (hM : IsClosed M) (hm : PolyDescription f (Subtype.val ⁻¹' M))
    (hs : ∀ i, IsClosed (S i)) (hp : ∀ i, PolyDescription f (Subtype.val ⁻¹' S i)) :
    ∃ κ : Type, ∃ T : Triangulation A κ, OnFaces T (Subtype.val ⁻¹' M) ∧
      ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  let u : A → (univ : Set (H n)) := fun x => ⟨f x,trivial⟩
  let e : (univ : Set (H n)) ≃ₜ H n := Homeomorph.Set.univ _
  have he : IsClosedEmbedding u := e.symm.isClosedEmbedding.comp h.1
  have hd : PolyDescription (Subtype.val : ↥(univ : Set (H n)) → H n) (range u) := by
    obtain ⟨D,t,g,hg,ht⟩ := hr
    have eq (x : (univ : Set (H n))) : x ∈ range u ↔ x.val ∈ range f :=
      ⟨fun ⟨y,hy⟩ => ⟨y,congrArg Subtype.val hy⟩,fun ⟨y,hy⟩ => ⟨y,Subtype.ext hy⟩⟩
    exact ⟨D,t,g,hg,fun x y hc => (eq x).trans ((ht x.val y.val hc).trans (eq y).symm)⟩
  let F : Option I → Set A := fun j => Subtype.val ⁻¹' Option.elim j M S
  have hc : ∀ j, IsClosed (F j) := by
    rintro (_ | i)
    · exact hM.preimage continuous_subtypeVal
    exact (hs i).preimage continuous_subtypeVal
  have hf : ∀ j, PolyDescription (Subtype.val ∘ u) (F j) := by
    rintro (_ | i)
    · exact hm
    exact hp i
  obtain ⟨κ,T,ht⟩ := poly_embedded_cells isOpen_univ he hd hc hf
  exact ⟨κ,T,ht none,fun i => ht (some i)⟩

/-- For pieces having polynomial sign descriptions in their individual
charts, only the common refinement on the junction remains. This does
not assume a simultaneous global embedding or chart agreement. -/
theorem CompactPieces.polynomial_reduction [Finite I] (h : CompactPieces C O K M)
    {f : ∀ j, K j → H n} (hf : ∀ j, Models C (K j) n (f j))
    (hr : ∀ j, PolyDescription id (range (f j)))
    (hm : ∀ j, PolyDescription (f j) (Subtype.val ⁻¹' M))
    (hs : ∀ i, IsClosed (S i))
    (hp : ∀ j i, PolyDescription (f j) (Subtype.val ⁻¹' S i)) :
    ∃ (P : Type) (L : P → Set M), LocallyFinite L ∧ (∀ p, IsCompact (L p)) ∧
      ∀ (κ : Type) (W : Triangulation M κ), (∀ p, OnFaces W (L p)) →
        ∃ c : CWComplex (univ : Set X), letI := c
          Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (S i) := by
  choose ι T ht using fun j => model_poly_cells (hf j) (hr j) h.closed (hm j) hs (hp j)
  obtain ⟨P,L,hl,hc,hg⟩ := WeierstrassLift.Relative.junction_reduction h.localFinite
    h.cover h.compact h.closed h.overlap T (fun j => (ht j).1)
  refine ⟨P,L,hl,hc,?_⟩
  intro κ W hw
  obtain ⟨R,_,hR⟩ := hg κ W hw
  exact ⟨complex R,⟨structureOf R⟩,fun i => (hR (S i) (fun j => (ht j).2 i)).adapted⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
