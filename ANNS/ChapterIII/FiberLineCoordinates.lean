module

public import ANNS.ChapterIII.FiberLineClass

/-! # ANNS III.2.205. Actual scalar coordinates on the total space in every rotated unitary frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}

abbrev phaseOf (t : Torus) := UedaEstimate.point t

theorem phase_ne (t : Torus) : phaseOf t ≠ 0 :=
  norm_ne_zero_iff.mp ((point_norm t).trans_ne one_ne_zero)

def coord (i : P.I) (z : Total V) : ℂ := (phaseOf (u i))⁻¹ * P.coeff i z 0

def insert (i : P.I) (x : X) (w : ℂ) : Total V :=
  ⟨x,P.write i x (fun _ => phaseOf (u i) * w)⟩

theorem coord_good (hi : z.proj ∈ P.U i) : P.total.Good (coord P u i) z :=
  (ComplexGeometry.Atlas.good_const _).mul (ComplexGeometry.Atlas.good_pi.mp (P.coeff_good hi) 0)

theorem coord_insert (hi : x ∈ P.U i) (w : ℂ) : coord P u i (insert P u i x w) = w := by
  change (phaseOf (u i))⁻¹ * P.read i x (P.write i x (fun _ => phaseOf (u i) * w)) 0 = w
  rw [P.read_write hi,inv_mul_cancel_left₀ (phase_ne _)]

theorem insert_coord (hi : z.proj ∈ P.U i) : insert P u i z.proj (coord P u i z) = z := by
  have e : (fun _ : Fin 1 => phaseOf (u i) * coord P u i z) = P.read i z.proj z.snd := by
    funext k
    rw [coord,mul_inv_cancel_left₀ (phase_ne _),Subsingleton.elim k 0]
    rfl
  unfold insert
  rw [e,P.write_read hi]

theorem proj_insert (i : P.I) (x : X) (w : ℂ) : (insert P u i x w).proj = x := rfl

variable {P}
variable [T2Space X] [SecondCountableTopology X]

theorem Represents.coord_change (p : Represents P a) (h : P.IsUnitaryFlat)
    (hi : x ∈ P.U i) (hj : x ∈ P.U j) (w : ℂ) :
    coord P u i (insert P u j x w) = transition (adjust a u) i j x * w := by
  change (phaseOf (u i))⁻¹ * P.read i x (P.write j x (fun _ => phaseOf (u j) * w)) 0 = _
  rw [← P.transition_apply hi hj,Matrix.mulVec,dotProduct,Fin.sum_univ_one,
    p.entry h i j x hi hj,← mul_assoc (transition a i j x),adjust_compatible a u i j x hi hj,
    mul_assoc (UedaEstimate.point (u i)),inv_mul_cancel_left₀ (phase_ne _)]

theorem Represents.overlap (p : Represents P a) (h : P.IsUnitaryFlat)
    (hi : z.proj ∈ P.U i) (hj : z.proj ∈ P.U j) :
    coord P u i z = transition (adjust a u) i j z.proj * coord P u j z :=
  (congrArg (coord P u i) (insert_coord P u hj)).symm.trans
    (p.coord_change u h hi hj _)

theorem Represents.insert_change (p : Represents P a) (h : P.IsUnitaryFlat)
    (hi : x ∈ P.U i) (hj : x ∈ P.U j) (w : ℂ) :
    insert P u i x (transition (adjust a u) i j x * w) = insert P u j x w := by
  rw [← p.coord_change u h hi hj]
  exact insert_coord P u (z := insert P u j x w) hi

end ANNS.ChapterIII.FiberExpansion.Line

