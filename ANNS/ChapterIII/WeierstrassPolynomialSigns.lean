module

public import ANNS.ChapterIII.WeierstrassPolynomialGlobal
public import ANNS.ChapterIII.WeierstrassApplication

/-! # Global ambient triangulations for finite polynomial sign descriptions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
open ANNS.ChapterII.Ringed
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations WeierstrassLift

variable {X E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership is determined by the signs of finitely many real polynomials
on the ambient coordinates. No chosen formula or degree bounds are needed. -/
def PolyDescription (e : X → E) (S : Set X) : Prop :=
  ∃ (J : Type) (_ : Finite J) (g : J → E → ℝ), (∀ j, IsRealPolynomial (g j)) ∧
    ∀ x y, (∀ j, (g j (e x) < 0 ↔ g j (e y) < 0) ∧
      (g j (e x) ≤ 0 ↔ g j (e y) ≤ 0)) → (x ∈ S ↔ y ∈ S)

variable {e : X → E} {S D : Set X}

theorem PolyDescription.of_zeros [Finite I] {g : I → E → ℝ} (hg : ∀ j, IsRealPolynomial (g j))
    (h : ∀ x, x ∈ S ↔ ∀ j, g j (e x) = 0) : PolyDescription e S := by
  refine ⟨I,inferInstance,g,hg,fun x y a => ?_⟩
  rw [h,h]
  exact forall_congr' fun j => by
    simp only [le_antisymm_iff]
    exact and_congr (a j).2 (not_lt.symm.trans ((not_congr (a j).1).trans not_lt))

theorem PolyDescription.univ (e : X → E) : PolyDescription e Set.univ :=
  ⟨Unit,inferInstance,fun _ _ => 0,fun _ => IsRealPolynomial.const _,fun _ _ _ => Iff.rfl⟩

theorem PolyDescription.inter (h : PolyDescription e S) (g : PolyDescription e D) :
    PolyDescription e (S ∩ D) := by
  obtain ⟨I,t,F,hF,hf⟩ := h
  obtain ⟨J,u,G,hG,hg⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim F G,?_,fun x y a =>
    and_congr (hf x y fun i => a (.inl i)) (hg x y fun j => a (.inr j))⟩
  rintro (i | j)
  · exact hF i
  exact hG j

variable [FiniteDimensional ℝ E] [TopologicalSpace X] {O : Set E} {u : X → O}
    {A : I → Set X}

theorem poly_embedded_cells [Finite I] (ho : IsOpen O) (hu : IsClosedEmbedding u)
    (hr : PolyDescription (Subtype.val : O → E) (range u))
    (hs : ∀ i, IsClosed (A i)) (ha : ∀ i, PolyDescription (Subtype.val ∘ u) (A i)) :
    ∃ κ : Type, ∃ T : Triangulation X κ, ∀ i, OnFaces T (A i) := by
  obtain ⟨J,t,g,hg,he⟩ := hr
  choose K f G hG h using ha
  let Z := J ⊕ (Σ i, K i)
  let F : Z → E → ℝ := Sum.elim g (fun p => G p.1 p.2)
  have hF : ∀ j, IsRealPolynomial (F j) := by
    rintro (j | p)
    · exact hg j
    exact hG _ _
  obtain ⟨ι,T,ht⟩ := polynomial_open hF ho
  have hR : OnFaces T (range u) :=
    ⟨hu.isClosed_range,fun {x y} hxy => (he x y fun j => ht hxy (.inl j)).mp⟩
  obtain ⟨R,hR'⟩ := hR.embedded_cells hu.isEmbedding
  exact ⟨_,R,fun i => ⟨hs i,fun {x y} hxy =>
    (h i x y fun j => ht (hR' hxy) (.inr ⟨i,j⟩)).mp⟩⟩

theorem poly_embedded [Finite I] (ho : IsOpen O) (hu : IsClosedEmbedding u)
    (hr : PolyDescription (Subtype.val : O → E) (range u))
    (hs : ∀ i, IsClosed (A i)) (ha : ∀ i, PolyDescription (Subtype.val ∘ u) (A i)) :
    ∃ c : CWComplex (Set.univ : Set X), letI := c
      Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (A i) := by
  let _ : T2Space X := hu.isEmbedding.t2Space
  obtain ⟨_,T,ht⟩ := poly_embedded_cells ho hu hr hs ha
  exact ⟨CWBridge.complex T,⟨CWBridge.structureOf T⟩,fun i => (ht i).adapted⟩

theorem theorem_2_55_polynomial_signs {R : LocRingSpC} {m : ℕ} {A : Set R.space}
    {B : Fin m → Set (vanishing R A).base} {e : R.space → O}
    (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (ho : IsOpen O) (he : IsClosedEmbedding e)
    (hr : PolyDescription (Subtype.val : O → E) (range e))
    (da : PolyDescription (Subtype.val ∘ e) A)
    (db : ∀ j, PolyDescription (Subtype.val ∘ e) ((vanishing R A).j '' B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  let := h.hausdorff
  let F : Option (Fin m) → Set R.space
    | none => A
    | some j => (vanishing R A).j '' B j
  have hc : ∀ i, IsClosed (F i) := by
    rintro (_ | j)
    · exact analytic_closed ha
    exact analytic_closed (IdealComparison.image_analytic _ _ (finite_vanishing h ha) (hb j))
  have hd : ∀ i, PolyDescription (Subtype.val ∘ e) (F i) := by
    rintro (_ | j)
    · exact da
    exact db j
  obtain ⟨_,T,ht⟩ := poly_embedded_cells ho he hr hc hd
  refine (ht none).triangulates (fun j => ht (some j)) ?_
  rintro j _ ⟨x,_,rfl⟩
  exact (support_vanishing ha).le x.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
