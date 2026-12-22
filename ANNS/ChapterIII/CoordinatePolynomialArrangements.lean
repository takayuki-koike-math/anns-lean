module

public import ANNS.ChapterIII.CoordinatePolynomialFibers
public import ANNS.ChapterIII.FiniteArrangementMaps
public import ANNS.ChapterIII.DiagonalSystems

/-! # III.2.55 for affine tests after coordinate polynomials

Each coordinate can use its own complex polynomial. All the critical
values are included among the tests for the base triangulation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations
namespace CoordinatePolynomial
open Polynomial

open FiniteLift ComplexGeometry.AnalyticGeometry

variable {I J Z : Type} [Fintype I] [TopologicalSpace Z] {e : Z → (I → ℂ)}
    {P : I → ℂ[X]} {F : J → Set (I → ℂ)}

abbrev Critical (P : I → ℂ[X]) := Σ i, ↥(exceptional (P i))

def wall (P : I → ℂ[X]) (v : Critical P) : Set (I → ℂ) := {y | y v.1 = v.2.val}

theorem flat_wall (P : I → ℂ[X]) (v : Critical P) : Flat (wall P v) := by
  obtain ⟨L,h⟩ := DiagonalPower.flat_wall v.1
  refine ⟨L,?_⟩
  intro x hx y
  change x v.1 = v.2.val at hx
  change y v.1 = v.2.val ↔ _
  have hz := h 0 rfl (y - x)
  rw [sub_zero] at hz
  change y v.1 - x v.1 = 0 ↔ _ at hz
  rwa [hx,sub_eq_zero] at hz

/-- Triangulate the full source first. The global count is detected by
the added coordinate walls, independently of the marked flats. -/
theorem global_cells (hp : ∀ i, 0 < (P i).natDegree)
    (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F) :
    ∃ κ : Type, ∃ U : Triangulation (I → ℂ) κ,
      ∀ j, OnFaces U (evalMap P ⁻¹' F j) := by
  let G : J ⊕ Critical P → Set (I → ℂ) := Sum.elim F (wall P)
  have hg : ∀ k, Flat (G k) := by
    rintro (j|v)
    · exact hf j
    exact flat_wall _ v
  obtain ⟨_,T,ht⟩ := flat_cells (e := id) IsOpenEmbedding.id hg
    (PanelGluing.finite_range_sum hl (locallyFinite_of_finite _))
  have tests (k) : OnFaces T (G k) := ht _ (hg k).closed (Detected.test k)
  have hd {y z} (he : Shared T y z) :
      (evalMap P ⁻¹' {y}).ncard = (evalMap P ⁻¹' {z}).ncard := by
    apply count hp
    intro i c hc
    have hw := tests (.inr ⟨i,c,hc⟩)
    exact ⟨hw.shared he,hw.shared he.symm⟩
  obtain ⟨U,hu⟩ := pullback_cells (proper hp) (finite hp)
    (over_faces_of_count (proper hp) (isOpen hp) (finite hp) hd)
  exact ⟨_,U,fun j => hu _ (tests (.inl j))⟩

theorem domain_cells (he : IsOpenEmbedding e) (hp : ∀ i, 0 < (P i).natDegree)
    (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F) :
    ∃ κ : Type, ∃ U : Triangulation Z κ, ∀ S : Set Z, IsClosed S →
      Detected F (evalMap P ∘ e) S → OnFaces U S := by
  obtain ⟨_,T,ht⟩ := global_cells hp hf hl
  obtain ⟨κ,U,hu⟩ := open_cells T he.isOpen_range
  let d := he.isEmbedding.toHomeomorph
  refine ⟨κ,along d U,fun _ hs hd => ⟨hs,?_⟩⟩
  intro x y h
  have hh := hu (x := d x) (y := d y) h
  exact hd (fun j => ⟨(ht j).shared hh,(ht j).shared hh.symm⟩)

theorem ambient_system {m : ℕ} {V : Set (I → ℂ)} (hv : IsOpen V)
    (hp : ∀ i, 0 < (P i).natDegree)
    (a : I → ℂ) (c : ℂ) (b : Fin m → I → ℂ) (d : Fin m → ℂ) :
    Triangulates {x : V | (∑ i, a i * (P i).eval (x.val i)) = c}
      (fun j => {x : V | (∑ i, a i * (P i).eval (x.val i)) = c ∧
        (∑ i, b j i * (P i).eval (x.val i)) = d j}) := by
  let G : Option (Fin m) → Set (I → ℂ) := fun j =>
    j.elim (DiagonalPower.level a c) (fun k => DiagonalPower.level (b k) (d k))
  have hg : ∀ j, Flat (G j) := by
    rintro (_|j) <;> exact DiagonalPower.level_flat _ _
  obtain ⟨_,T,ht⟩ := domain_cells hv.isOpenEmbedding_subtypeVal hp hg (locallyFinite_of_finite _)
  have hc := (proper hp).continuous.comp (continuous_subtypeVal (p := (· ∈ V)))
  have hs (j) : OnFaces T ((evalMap P ∘ Subtype.val) ⁻¹' G j) :=
    ht _ ((hg j).closed.preimage hc) (Detected.test _)
  exact (hs none).triangulates (fun j => (hs none).inter (hs (some j)))
    (fun _ _ hx => hx.1)

end CoordinatePolynomial
end ANNS.ChapterIII.Triangulations
