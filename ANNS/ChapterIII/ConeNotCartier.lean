module

public import ANNS.ChapterIII.ConeAxisPull
public import ANNS.ChapterIII.CartierStalk
public import ANNS.ChapterIII.DivisorGlobalIdeal

/-! # ANNS III.2.68. The local obstruction to a Cartier equation, and the Cartier equation for twice the line -/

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

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

variable {Ω : Opens X.space} {d e : Section X Ω} {m n : ℤ}

theorem not_cartier (h : vertex ∈ Ω) (d : Section X Ω) : ¬ Represents d 1 := by
  intro hd
  let p : pre coverMap Ω := ⟨(0 : H 2),show π 0 ∈ Ω from vertex_zero ▸ h⟩
  have he := full.evaluate d p
  rw [forced_axis hd,axis_value] at he
  exact obstruction _ he

theorem no_equation (h : vertex ∈ Ω) (f : (M X Ω)ˣ) :
    ¬ ∀ p : Ω, p.val ≠ vertex → classAt X p f = transverse p.val := by
  intro he
  apply not_cartier h (principal X Ω f)
  intro p hp
  rw [zpow_one]
  exact he p hp

def doubleLine := principal X ⊤ (liftUnit (regular_coordinate 0))

theorem effective : Effective doubleLine := Twist.global_effective _

theorem double_equation (Ω : Opens X.space) :
    Represents (Ω := Ω) (restrict le_top doubleLine) 2 := by
  intro p hp
  have e : (restrict le_top doubleLine : Section X Ω).val p = positive (regular_germ p.val 0) :=
    class_lift (regular_coordinate 0) ⟨_,trivial⟩
  exact e.trans ((doubled p.val hp).trans (zpow_natCast (transverse p.val) 2).symm)

theorem Represents.div (hd : Represents d m) (he : Represents e n) :
    Represents (d/e) (m-n) := by
  intro p hp
  change evaluate X p (d/e) = _
  rw [map_div,zpow_sub,div_eq_mul_inv]
  exact congrArg₂ (fun a b : Fiber X p.val ↦ a * b⁻¹) (hd p hp) (he p hp)

theorem Represents.zpow (hd : Represents d m) (k : ℤ) :
    Represents (d^k) (m*k) := by
  intro p hp
  change evaluate X p (d^k) = _
  rw [map_zpow]
  exact (congrArg (· ^ k) (hd p hp)).trans (zpow_mul (transverse p.val) m k).symm

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
