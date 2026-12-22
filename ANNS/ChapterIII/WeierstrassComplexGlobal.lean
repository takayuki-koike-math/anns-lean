module

public import ANNS.ChapterIII.WeierstrassGlobal

/-! # III.2.55 with the published hypotheses on the manifold and the analytic subsets -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

open ANNS.ChapterII.Ringed

variable {R : LocRingSpC} {m n : ℕ} {A : Set R.space}

theorem ambient_triangulation_global (h : IsComplexManifold R) (hn : PureDim R n)
    (ha : AnalyticSubset R A) {Z : Fin m → Set R.space}
    (hz : ∀ j, AnalyticSubset R (Z j)) (he : ∀ j, Z j ⊆ A) : Triangulates A Z :=
  ambient_triangulation real_triangulation h hn ha hz he

theorem theorem_2_55_global (h : IsComplexManifold R) (hn : PureDim R n)
    (ha : AnalyticSubset R A) {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) :=
  theorem_2_55 real_triangulation h hn ha hb

theorem complex_manifold_cells {I : Type} [Finite I] (h : IsComplexManifold R) (hn : PureDim R n)
    {S : I → Set R.space} (hs : ∀ i, AnalyticSubset R (S i)) :
    ∃ κ : Type, ∃ T : Triangulation R.space κ, ∀ i, OnFaces T (S i) := by
  let := h.hausdorff
  let := h.countable
  choose a hd using fun x => (hn x).patch
  exact semianalytic_global (forget (ComplexGeometry.induced a) hd)
    (fun i => semianalytic_zero (real_zero a (hs i))) (fun i => analytic_closed (hs i))
    (locallyFinite_of_finite S)

/-- No reducedness or dimension condition on the closed subspace itself. -/
theorem closed_complex_cells {I : Type} [Finite I] (h : IsComplexManifold R) (hn : PureDim R n)
    (J : DefiningIdeal R) (hj : J.IsCoherent)
    {S : I → Set J.base} (hs : ∀ i, AnalyticSubset J.object (S i)) :
    ∃ κ : Type, ∃ T : Triangulation J.base κ, ∀ i, OnFaces T (S i) := by
  let := h.hausdorff
  let F : Option I → Set R.space := fun i => Option.elim i (range J.j) (fun i => J.j '' S i)
  have hf (i) : AnalyticSubset R (F i) := by
    cases i with
    | none =>
      change AnalyticSubset R (range J.inclusionMap.val.base)
      rw [J.inclusion_range]
      exact analytic_support J hj.1
    | some i => exact IdealComparison.image_analytic J _ hj.1 (hs i)
  obtain ⟨κ,T,ht⟩ := complex_manifold_cells h hn hf
  have he : IsEmbedding J.j := J.inclusion_closed.isEmbedding
  obtain ⟨U,hu⟩ := (ht none).embedded_cells he
  refine ⟨_,U,fun i => ⟨analytic_closed (hs i),?_⟩⟩
  intro x y e hx
  obtain ⟨z,hz,he'⟩ := (ht (some i)).shared (hu e) ⟨x,hx,rfl⟩
  exact he.injective he' ▸ hz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
