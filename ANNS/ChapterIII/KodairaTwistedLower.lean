module

public import ANNS.ChapterIII.KodairaCompactLower
public import ANNS.ChapterIII.KodairaMonotone
public import ANNS.ChapterIII.KodairaPoleCriterion

/-! # ANNS III.2.136. Accumulation of lower bounds for the twisted powers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict

theorem Lower.add {S : OneOne.Mat n} (h : Lower G R C) (k : Lower G S D) :
    Lower G (R + S) (C+D) := by
  rw [Lower,Complex.ofReal_add,add_smul,add_add_add_comm]
  exact Matrix.PosSemidef.add h k

theorem Lower.unit (h : Lower G R C) (hg : G.PosSemidef) (hm : C + 1 ≤ (m : ℝ)) :
    ((m : ℂ) • G + R - (1 : ℂ) • G).PosSemidef := by
  have hh := h.mono hg (show C ≤ (m : ℝ) - 1 by linarith)
  rw [Lower,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one,sub_smul,
    ← add_sub_assoc,add_comm R] at hh
  exact hh

theorem hessian_add {u v : X → ℝ} (b : A.Pure n) (hu : A.RealCOn ∞ u univ)
    (hv : A.RealCOn ∞ v univ) (x : X) :
    hessianAt b (u+v) x = hessianAt b u x + hessianAt b v x := by
  have ha : ContDiffAt ℝ ∞ (u ∘ (b.coord x).symm) (b.coord x x) :=
    (realC_iff (b.admitted x) (b.mem x)).mp (hu x trivial)
  have hb : ContDiffAt ℝ ∞ (v ∘ (b.coord x).symm) (b.coord x x) :=
    (realC_iff (b.admitted x) (b.mem x)).mp (hv x trivial)
  exact matrix_add (ha.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) (hb.of_le (by simp))

variable [T2Space X] [ParacompactSpace X]
    (L : HolBundle.Object A 1) (h : L.data.Metric) (b : A.Pure n) (hp : h.IsPositive)
    (k : (inverseCanonical b).data.Metric)

theorem shifted_twist_lower {v : X → ℝ} (hv : A.RealCOn ∞ v univ)
    (h₁ : ∀ x,Lower (centralCurvature h b x) (centralCurvature k b x) C)
    (h₂ : ∀ x,Lower (centralCurvature h b x) (hessianAt b v x) D)
    (hm : C + D + 1 ≤ (m : ℝ)) :
    SmoothCurvatureLower (curvatureMetric h hp b)
      (LineWeights.shift (twistedPower L h b k m) hv) (fun _ => 1) := by
  intro x
  rw [central_shift (adjointTwist b (HolBundle.Line.power L m)),twisted_curvature,
    Complex.ofReal_one,add_assoc]
  exact ((h₁ x).add (h₂ x)).unit (centralCurvature_pos h hp b x).posSemidef hm
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
