module

public import ANNS.ChapterIII.SpaceBundleSections
public import ANNS.ChapterIII.InfinitesimalSection

/-! # ANNS III.2.58. Nonreduced spaces lose even invertible 1 by 1 matrices under evaluation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

/-- The matrix of a scalar gauge on a line. -/
def scalarGauge (u : (Sections X.space D)ˣ) : Mat X 1 D :=
  Units.map (Matrix.scalar (Fin 1) (α := Sections X.space D)).toMonoidHom u

theorem scalarGauge_entry (u : (Sections X.space D)ˣ) :
    (scalarGauge (X := X) u).val 0 0 = u.val := by
  change Matrix.scalar (Fin 1) u.val 0 0 = u.val
  simp

theorem scalarGauge_evaluation (u : (Sections X.space D)ˣ) (x : D)
    (hu : X.value x u.val = 1) :
    eval X x (scalarGauge (X := X) u) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hi,hj]
  change X.value x ((scalarGauge (X := X) u).val 0 0) = (1 : Matrix (Fin 1) _ ℂ) 0 0
  rw [scalarGauge_entry,hu,Matrix.one_apply_eq]

open Atlas.DoublePoint

def epsilonUnit : (Sections (power 1).object.space ⊤)ˣ where
  val := 1 + infinitesimal
  inv := 1 - infinitesimal
  val_inv := by rw [← sq_sub_sq,one_pow,infinitesimal_square,sub_zero]
  inv_val := by rw [mul_comm,← sq_sub_sq,one_pow,infinitesimal_square,sub_zero]

theorem nonreduced :
    ∃ g : Mat (power 1).object 1 ⊤, g ≠ 1 ∧
      ∀ x : (⊤ : Opens (power 1).object.space), eval (power 1).object x g = 1 := by
  refine ⟨scalarGauge (X := (power 1).object) epsilonUnit,?_,?_⟩
  · intro he
    have e := scalarGauge_entry (X := (power 1).object) epsilonUnit
    rw [he] at e
    change (1 : Matrix (Fin 1) _ (Sections (power 1).object.space ⊤)) 0 0 =
      1 + infinitesimal at e
    rw [Matrix.one_apply_eq] at e
    exact infinitesimal_ne (add_left_cancel (e.symm.trans (add_zero _).symm))
  · intro x
    apply scalarGauge_evaluation
    change (power 1).object.value x (1 + infinitesimal) = 1
    rw [map_add,map_one,infinitesimal_value,add_zero]

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
