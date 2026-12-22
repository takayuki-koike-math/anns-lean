module

public import ANNS.ChapterIII.DiagonalPowerFibers
public import ANNS.ChapterIII.EmbeddedArrangements

/-! # III.2.55 for simultaneous diagonal equations in arbitrary dimension

Take a positive power in each coordinate, then impose a locally finite
arrangement of affine conditions. The domain can be any open subset and
need not be invariant under the power map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

namespace DiagonalPower
open FiniteLift ComplexGeometry.AnalyticGeometry

variable {I J : Type} [Fintype I] {n : I → ℕ} {F : J → Set (I → ℂ)}
    {X : Type} [TopologicalSpace X] {e : X → (I → ℂ)}

def wall (i : I) : Set (I → ℂ) := {y | y i = 0}

theorem flat_wall (i : I) : Flat (wall i) := by
  let P : Submodule ℝ (I → ℂ) :=
    { carrier := wall i
      zero_mem' := rfl
      add_mem' := by
        intro x y hx hy
        exact (congrArg₂ (· + ·) (show x i = 0 from hx) (show y i = 0 from hy)).trans (add_zero _)
      smul_mem' := by
        intro a x hx
        exact (congrArg (a • ·) (show x i = 0 from hx)).trans (smul_zero _) }
  exact Flat.linear P

theorem global_cells (hn : ∀ i, 0 < n i) (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F) :
    ∃ κ : Type, ∃ U : Triangulation (I → ℂ) κ,
      ∀ j, OnFaces U (power n ⁻¹' F j) := by
  let G : J ⊕ I → Set (I → ℂ) := Sum.elim F wall
  have hg : ∀ k, Flat (G k) := by
    rintro (j|i)
    · exact hf j
    exact flat_wall i
  obtain ⟨_,T,ht⟩ := flat_cells (e := id) IsOpenEmbedding.id hg
    (PanelGluing.finite_range_sum hl (locallyFinite_of_finite _))
  have tests (k) : OnFaces T (G k) := ht _ (hg k).closed (Detected.test k)
  have hd {y z} (he : Shared T y z) :
      (power n ⁻¹' {y}).ncard = (power n ⁻¹' {z}).ncard :=
    count hn fun i => ⟨(tests (.inr i)).shared he,(tests (.inr i)).shared he.symm⟩
  obtain ⟨U,hu⟩ := pullback_cells (proper hn) (finite hn)
    (over_faces_of_count (proper hn) (isOpen hn) (finite hn) hd)
  exact ⟨_,U,fun j => hu _ (tests (.inl j))⟩

/-- All relatively closed predicates determined by the power tests are
handled at once. The coordinate map only needs to be an open embedding. -/
theorem domain_cells (he : IsOpenEmbedding e) (hn : ∀ i, 0 < n i)
    (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F) :
    ∃ κ : Type, ∃ U : Triangulation X κ, ∀ S : Set X, IsClosed S →
      Detected F (power n ∘ e) S → OnFaces U S := by
  obtain ⟨_,T,ht⟩ := global_cells hn hf hl
  obtain ⟨κ,U,hu⟩ := open_cells T he.isOpen_range
  let d := he.isEmbedding.toHomeomorph
  refine ⟨κ,along d U,fun _ hs hd => ⟨hs,?_⟩⟩
  intro x y h
  have hh := hu (x := d x) (y := d y) h
  exact hd (fun j => ⟨(ht j).shared hh,(ht j).shared hh.symm⟩)

/-- The zero set of one of the equations can itself be used as ambient space. -/
theorem trace_cells (he : IsOpenEmbedding e) (hn : ∀ i, 0 < n i)
    (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F) {S : Set X}
    (hs : IsClosed S) (hd : Detected F (power n ∘ e) S) :
    ∃ κ : Type, ∃ U : Triangulation S κ,
      ∀ j, OnFaces U ((fun x : S => power n (e x.val)) ⁻¹' F j) := by
  let := he.isEmbedding.t2Space
  obtain ⟨κ,T,ht⟩ := domain_cells he hn hf hl
  have hr : OnFaces T (range (Subtype.val : S → X)) := by
    rw [Subtype.range_coe]
    exact ht _ hs hd
  obtain ⟨U,hu⟩ := hr.embedded_cells IsEmbedding.subtypeVal
  have hc := (proper hn).continuous.comp he.continuous
  refine ⟨κ,U,fun j => ⟨(hf j).closed.preimage (hc.comp continuous_subtypeVal),?_⟩⟩
  exact fun h => (ht _ ((hf j).closed.preimage hc) (Detected.test j)).shared (hu h)

/-- For complex affine subspaces this includes simultaneous diagonal
polynomial systems, with the same exponents in each test. -/
theorem complex_arrangement {m : ℕ} {V : Set (I → ℂ)} (hv : IsOpen V)
    (hn : ∀ i, 0 < n i) (P : Fin m → AffineSubspace ℂ (I → ℂ)) :
    Triangulates (univ : Set V)
      (fun j => (power n ∘ Subtype.val) ⁻¹' (P j : Set (I → ℂ))) := by
  obtain ⟨_,T,ht⟩ := domain_cells hv.isOpenEmbedding_subtypeVal hn
    (fun j => Flat.complex (P j)) (locallyFinite_of_finite _)
  have hc := (proper hn).continuous.comp (continuous_subtypeVal (p := (· ∈ V)))
  exact (OnFaces.univ (T := T)).triangulates
    (fun j => ht _ ((Flat.complex (P j)).closed.preimage hc) (Detected.test j))
    (fun _ => subset_univ _)

end DiagonalPower
end ANNS.ChapterIII.Triangulations

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed Triangulations DiagonalPower

theorem theorem_2_55_diagonal_powers {R : LocRingSpC} {m : ℕ} {A : Set R.space}
    {I J : Type} [Fintype I] {n : I → ℕ} {F : J → Set (I → ℂ)} {e : R.space → (I → ℂ)}
    (h : IsComplexSpace R) (he : IsOpenEmbedding e) (hn : ∀ i, 0 < n i)
    (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F)
    (ha : AnalyticSubset R A) {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (da : Detected F (power n ∘ e) A)
    (db : ∀ j, Detected F (power n ∘ e) ((vanishing R A).j '' B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  let := h.hausdorff
  obtain ⟨_,T,ht⟩ := domain_cells he hn hf hl
  refine (ht _ (analytic_closed ha) da).triangulates (fun j =>
    ht _ (analytic_closed (IdealComparison.image_analytic _ (B j)
      (finite_vanishing h ha) (hb j))) (db j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
