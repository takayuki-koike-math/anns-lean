module

public import ANNS.ChapterI.TriangleQuotient

/-! # The three ordered faces of the triangle quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Convexity

namespace ANNS.Triangle

theorem face_zero (z : StdSimplex ℝ (Fin 2)) :
    StdSimplex.map (0 : Fin 3).succAbove z = squareToTriangle (1, StdSimplex.homeomorphI z) := by
  ext i
  fin_cases i <;>
    simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Fin.sum_univ_two,
      StdSimplex.homeomorphI_apply_coe]
  linarith [z.total_fin_two]

theorem face_one (z : StdSimplex ℝ (Fin 2)) :
    StdSimplex.map (1 : Fin 3).succAbove z = squareToTriangle (0, StdSimplex.homeomorphI z) := by
  ext i
  fin_cases i <;>
    simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Fin.sum_univ_two,
      StdSimplex.homeomorphI_apply_coe]
  linarith [z.total_fin_two]

theorem face_two (z : StdSimplex ℝ (Fin 2)) :
    StdSimplex.map (2 : Fin 3).succAbove z = squareToTriangle (StdSimplex.homeomorphI z, 0) := by
  ext i
  fin_cases i <;>
    norm_num [squareToTriangle, StdSimplex.weights_map, Finsupp.mapDomain_fintype, Fin.sum_univ_two, Fin.succAbove,
      StdSimplex.homeomorphI_apply_coe]
  linarith [z.total_fin_two]

variable {X : Type*} [TopologicalSpace X] {x : X} {p : Path x x}

/-- The explicit filling of a null-homotopic loop, continuous at the cone vertex. -/
def nullHomotopyTriangle (H : p.Homotopy (Path.refl x)) : C(Simplex, X) :=
  descend ⟨fun q ↦ H (q.2, q.1), H.continuous.comp continuous_swap⟩ x
    (fun s ↦ by simp)

@[simp] theorem nullHomotopyTriangle_square (H : p.Homotopy (Path.refl x))
    (s t : unitInterval) :
    nullHomotopyTriangle H (squareToTriangle (s,t)) = H (t,s) :=
  descend_square _ _ _ _

theorem nullHomotopyTriangle_face_zero (H : p.Homotopy (Path.refl x))
    (z : StdSimplex ℝ (Fin 2)) : nullHomotopyTriangle H (StdSimplex.map (0 : Fin 3).succAbove z) = x := by
  rw [face_zero, nullHomotopyTriangle_square]
  exact H.target _

theorem nullHomotopyTriangle_face_one (H : p.Homotopy (Path.refl x))
    (z : StdSimplex ℝ (Fin 2)) : nullHomotopyTriangle H (StdSimplex.map (1 : Fin 3).succAbove z) = x := by
  rw [face_one, nullHomotopyTriangle_square]
  exact H.source _

theorem nullHomotopyTriangle_face_two (H : p.Homotopy (Path.refl x))
    (z : StdSimplex ℝ (Fin 2)) :
    nullHomotopyTriangle H (StdSimplex.map (2 : Fin 3).succAbove z) = p (StdSimplex.homeomorphI z) := by
  rw [face_two, nullHomotopyTriangle_square]
  exact H.apply_zero _

end ANNS.Triangle
