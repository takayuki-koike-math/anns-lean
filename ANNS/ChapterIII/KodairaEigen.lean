module

public import ANNS.ChapterIII.KodairaPowerMetric
public import ANNS.ChapterIII.CurvatureUnitSpectrum
public import ANNS.ChapterIII.MatrixInertia

/-! # ANNS III.2.136. Relative eigenvalues and simultaneous matrix lower bounds -/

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

def Lower (G R : OneOne.Mat n) (C : ℝ) := (R + (C : ℂ) • G).PosSemidef

theorem lower_of_eigen (hg : G.PosDef) (hr : R.IsHermitian)
    (he : ∀ i, -C ≤ eigen hg hr i) : Lower G R C := by
  let d := increasingFrame hg hr
  have heq : d.γ = eigen hg hr := increasing_values hg hr
  have hb : pull (R + (C : ℂ) • G) d.B = pull R d.B + (C : ℂ) • pull G d.B := by
    simp only [pull, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul]
  apply (Sylvester.posSemidef_pull _ d.nonsingular).mp
  rw [hb,d.unit,d.spectrum]
  have hx : Bidegree.FiberHodge.diag d.γ + (C : ℂ) • (1 : OneOne.Mat n) =
      Matrix.diagonal (fun i => ((d.γ i + C : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Bidegree.FiberHodge.diag,h]
  rw [hx]
  apply Matrix.PosSemidef.diagonal
  intro i
  rw [heq]
  exact Complex.nonneg_iff.mpr ⟨by simpa using (neg_le_iff_add_nonneg.mp (he i)),rfl⟩

theorem Lower.mono (h : Lower G R C) (hg : G.PosSemidef) (hCD : C ≤ D) : Lower G R D := by
  have hp := hg.smul (Complex.nonneg_iff.mpr
    ⟨sub_nonneg.mpr hCD,rfl⟩ : (0:ℂ) ≤ ((D-C : ℝ) : ℂ))
  unfold Lower at *
  rw [Complex.ofReal_sub,sub_smul] at hp
  simpa only [add_assoc,add_sub_cancel] using h.add hp
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
