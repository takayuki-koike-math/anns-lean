module

public import ANNS.ChapterIII.ConeFibres
public import ANNS.ChapterIII.SquareRamification

/-! # ANNS III.2.68. Local sheets of the sign quotient obtained by inverting the square map -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

namespace Sheet

open Ramification.Square

structure Data where
  i : Fin 2
  r : ℂ → ℂ
  D : Set ℂ
  E : Set ℂ
  avoids : ∀ a ∈ D, a ≠ 0
  branch : Biholomorphic sq r D E

variable (u : Data)
def src : Opens (H 2) :=
  ⟨{w | w u.i ∈ u.D},u.branch.source.preimage (continuous_apply _)⟩
def tgt : Opens (H 3) :=
  ⟨{p | p u.i.castSucc ∈ u.E},u.branch.target.preimage (continuous_apply _)⟩

theorem exists_at {w : H 2} (hw : w ≠ 0) : ∃ u : Data, w ∈ src u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have hn : w i ≠ 0 := hi
  obtain ⟨r,D,E,hd,_,hD,_,hb⟩ := Biholomorphic.local_inverse
    (Ramification.Square.analytic (w i)) (derivative hn)
    (isClosed_singleton.isOpen_compl.mem_nhds (show w i ∈ ({0} : Set ℂ)ᶜ from hn)) univ_mem
  exact ⟨⟨i,r,D,E,fun _ ha ↦ hD ha,hb⟩,hd⟩

theorem square (w : H 2) (i : Fin 2) : Φ w i.castSucc = (w i) ^ 2 := by
  fin_cases i <;> rfl

theorem into {w : H 2} (hw : w ∈ src u) : Φ w ∈ tgt u := by
  change Φ w u.i.castSucc ∈ u.E
  rw [square]
  exact u.branch.map hw

def root (z : H 3) : ℂ := u.r (z u.i.castSucc)

theorem root_ne {z : H 3} (hz : z ∈ tgt u) : root u z ≠ 0 :=
  u.avoids _ (u.branch.invMap hz)

theorem root_sq {z : H 3} (hz : z ∈ tgt u) : root u z ^ 2 = z u.i.castSucc :=
  u.branch.right hz

def back (z : H 3) (j : Fin 2) : ℂ :=
  if j = u.i then root u z else z 2 / root u z

theorem back_mem {z : H 3} (hz : z ∈ tgt u) : back u z ∈ src u := by
  change back u z u.i ∈ u.D
  rw [back,ite_eq_left rfl]
  exact u.branch.invMap hz

theorem back_analytic {z : H 3} (hz : z ∈ tgt u) : AnalyticAt ℂ (back u) z := by
  have ha : AnalyticAt ℂ (root u) z :=
    (u.branch.backward _ hz).comp_of_eq (Oka.Grauert.Coordinate.analytic_coord u.i.castSucc z) rfl
  apply (analyticAt_pi_iff (f := fun i x ↦ back u x i)).mpr
  intro i
  by_cases hi : i = u.i
  · simp only [back,ite_eq_left hi]
    exact ha
  simp only [back,ite_eq_right hi]
  exact (Oka.Grauert.Coordinate.analytic_coord 2 z).div ha (root_ne u hz)

end Sheet

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
