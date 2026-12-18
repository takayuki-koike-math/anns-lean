module

public import Oka.PivotLinear
public import Oka.RankByMinors

/-! Coordinate projections detecting the rank and the kernel of a matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R k : Type} [CommRing R] [Field k] {I J K : Type}
variable {c : k →+* R} {ε : R →+* k}
variable {A : (I → R) →ₗ[R] (J → R)} {a : (I → k) →ₗ[k] (J → k)}

variable [Fintype I] [Fintype J] {n : ℕ}

omit [Fintype I] [Fintype J] in
theorem select_coordinates (H : Matrix J I k) (e : K → J) [Fintype I] :
    (LinearMap.funLeft k k e).comp (columns H.col) = columns (H.submatrix e id).col := by
  apply LinearMap.ext
  intro x
  funext j
  rw [LinearMap.comp_apply,LinearMap.funLeft_apply,columns_row,columns_row]
  rfl

omit [Fintype J] in
theorem onto_coordinates (H : Matrix J I k) (e : Fin n → J) (h : n ≤ (H.submatrix e id).rank) :
    Function.Surjective ((LinearMap.funLeft k k e).comp (columns H.col)) := by
  rw [select_coordinates,← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rwa [rank,Module.finrank_pi,Fintype.card_fin]

theorem detect_coordinates (H : Matrix J I k) (e : K → J) [Fintype K]
    (h : H.rank ≤ (H.submatrix e id).rank) {x : I → k}
    (a : (LinearMap.funLeft k k e) (columns H.col x) = 0) :
    columns H.col x = 0 := by
  let f := columns (R := k) H.col
  let g := LinearMap.funLeft k k e
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := (g.comp f).finrank_range_add_finrank_ker
  have l := f.ker_le_ker_comp g
  have r : Module.finrank k f.range ≤ Module.finrank k (g.comp f).range := by
    dsimp only [g,f]
    rwa [select_coordinates,rank,rank]
  have z := Submodule.finrank_mono l
  have j := Submodule.eq_of_le_of_finrank_eq l (by omega)
  change x ∈ f.ker
  rw [j]
  exact a

theorem choose_coordinates (H : Matrix J I ℂ) (h : n ≤ H.rank) :
    ∃ e : Fin n → J, n ≤ (H.submatrix e id).rank := by
  obtain ⟨e,d,hd⟩ := (LocalRank.rank_by_minors H).mp h
  exact ⟨e,(LocalRank.rank_by_minors _).mpr ⟨id,d,hd⟩⟩
end Oka.Grauert.Perfect
