module

public import ANNS.ChapterIII.BundleCurrentKernel
public import ANNS.ChapterIII.CurrentCoefficientGluing

/-! # ANNS III.2.114. Restricting a distribution column to a nested display -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction

namespace Display

variable (a b c : P.Display)

open Bidegree.Frame

abbrev window (T : Opens X) : Opens (H a.dim) := (a.cut T).domain

theorem window_mono (h : T ≤ U) : a.window T ≤ a.window U :=
  fun _ hz ↦ ⟨hz.1,hz.2.1,h hz.2.2⟩

theorem window_inter (T U : Opens X) : a.window (T ⊓ U) = a.window T ⊓ a.window U := by
  apply le_antisymm (le_inf (a.window_mono inf_le_left) (a.window_mono inf_le_right))
  exact fun _ hz ↦ ⟨hz.1.1,hz.1.2.1,hz.1.2.2,hz.2.2.2⟩

theorem window_le (h : T ≤ U) : (a.cut T).base ≤ (a.cut U).base :=
  inf_le_inf_left _ h

theorem send_window (h : T ≤ U) (i j : Fin r) (η : Field (Test (a.window T)) a.dim) :
    (a.cut T).send (a.cut U) (a.window_le h) i j η =
      if i = j then push (a.window_mono h) η else 0 := by
  apply (a.cut U).test_ext
  intro x hx
  by_cases he : x ∈ (a.cut T).base
  · rw [(a.cut T).send_eq _ _ _ _ _ he]
    change a.coefficient a i j x • Bidegree.back (Jacobian.hol (a.coords a) (a.e x))
      (ev (a.e x) η) = ev (a.e x) _
    rw [a.coords_self hx.1,back_one,coefficient,a.frame.read_write (a.valid hx.1)]
    by_cases hj : i = j <;> simp [hj,ev_push]
  rw [(a.cut T).send_out _ _ _ _ _ hx he]
  split
  · rw [ev_push]
    symm
    apply ev_zero
    intro hz
    have hf : a.e.symm (a.e x) ∈ (a.cut T).base := hz.2
    rw [a.e.left_inv (a.source hx.1)] at hf
    exact he hf
  rw [map_zero]

theorem transformCurrent_window (h : T ≤ U) (S : DistributionColumn (a.window U) r) (i : Fin r) :
    (a.cut T).transformCurrent (a.cut U) (a.window_le h) S i =
      restrict (a.window_mono h) (S i) := by
  apply action_ext
  intro φ v
  rw [transformCurrent_action,restrict_action,Finset.sum_eq_single i]
  · rw [a.send_window h,ite_eq_left rfl]
  · intro j _ hj
    rw [a.send_window h,ite_eq_right hj.symm,map_zero]
  simp

def takeColumn (S : P.CurrentForm U p q) : DistributionColumn (a.window U) r :=
  S.val ⟨a.cut U,a.cut_in U⟩

theorem take_restrict (h : T ≤ U) (S : P.CurrentForm U p q) (i : Fin r) :
    a.takeColumn (P.restrictCurrent p q h S) i =
      restrict (a.window_mono h) (a.takeColumn S i) := by
  change S.val ⟨a.cut T,(a.cut_in T).trans h⟩ i = _
  rw [S.change _ (a.cut U) _ (a.cut_in U) (a.window_le h)]
  exact a.transformCurrent_window h _ i

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
