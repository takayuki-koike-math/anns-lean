module

public import Oka.ForsterRealize
public import Oka.AnalyticEvaluation

/-! Every standard row of constants can be imposed on a single patch of a compatible family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace Frame
variable (F : Frame M n)

def basis (j : Fin n) : F.Row := fun i => if i = j then 1 else 0

theorem basis_value (j : Fin n) (h : x ∈ F.U) :
    F.value h (F.basis j) = atGerm (F.s j) x := by
  have he : F.sectionOf (F.basis j) = rst M le_top (F.s j) := by
    rw [sectionOf,Finset.sum_eq_single j]
    · simp [basis]
    · intro i _ hi
      simp [basis,hi]
    · simp
  rw [value,he,ComplexStalk.at_res]

abbrev E := F.I → ℂ

abbrev D : Opens F.E := Coordinates.domain F.V

def vector (a : F.Row) (z : F.E) (j : Fin n) : ℂ := (a j).function z

theorem basis_vector (j : Fin n) {z : F.E} (hz : z ∈ F.D) :
    F.vector (F.basis j) z = Pi.single j 1 := by
  funext i
  change ((F.basis j i).function (⟨z,hz⟩ : F.D)) = _
  rw [BoundedHolomorphic.function_apply]
  by_cases h : i = j
  · subst i
    rw [Pi.single_eq_same,basis,ite_eq_left rfl]
    rfl
  rw [Pi.single_eq_of_ne h,basis,ite_eq_right h]
  rfl
end Frame

theorem FrameCover.standard (C : FrameCover M n d) (i : C.T) (j : Fin n) :
    ∃ a : C.Parameters, a.val i = (C.F i).basis j :=
  C.prescribe i _ _ (fun _ h => (C.F i).basis_value j h)
end Oka.Grauert.Forster
