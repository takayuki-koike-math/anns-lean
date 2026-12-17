module

public import ANNS.ChapterIII.ProjectiveLineMetric
public import ANNS.ChapterIII.CurvePotential
public import ANNS.ChapterIII.LineIndependence

/-! # ANNS III.2.23. The Chern two-form and the Fubini–Study potential in both affine charts -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

open OneOne Bidegree
open scoped TensorProduct

abbrev tangentChart (i : Fin 2) := Tangent.curveDisplay (pureStd 1) (axis i)

def omega (i : Fin 2) (z : H 1) : Alg 1 :=
  ppForm singleRow (fsCover.localMatrix i z (full_target i z))

def chern (i : Fin 2) (z : H 1) : Alg 1 :=
  evaluate (tangentChart i).domain z ((fs.chernReal ⊤).val ⟨tangentChart i,le_top⟩)

theorem omega_eq (i : Fin 2) (z : H 1) : omega i z = omegaCoeff 1 scale z :=
  fsCover.fundamental i z _

theorem eq_ddc (i : Fin 2) (z : H 1) :
    omega i z = evaluate (tangentChart i).domain z
      (d (direction (tangentChart i).domain) (dc (direction (tangentChart i).domain)
        (logSection (tangentChart i).domain ⊗ₜ[ℂ] 1))) := by
  have hz : z ∈ (tangentChart i).domain := (Tangent.curve_domain _ _ _).mpr (full_target i z)
  exact (omega_eq i z).trans (ddc_curve (U := (tangentChart i).domain) hz).symm

theorem fs_curvature (i : Fin 2) (z : H 1) :
    fsCover.curvatureAt i z = ((2 / (1 + ‖z 0‖ ^ 2)^2 : ℝ) : ℂ) • volume 1 :=
  (fsCover.curvature_eq i z (full_target i z)).trans (formula_152 z)

theorem ratio (i : Fin 2) (z : H 1) :
    fsCover.curvatureAt i z = ((4 * Real.pi : ℝ) : ℂ) • omega i z := by
  rw [fsCover.curvature_eq i z (full_target i z),omega_eq,fs_ratio]

theorem chern_eq (i : Fin 2) (z : H 1) : chern i z = (2 : ℂ) • omega i z := by
  have e : chern i z = (scale : ℂ) • fsCover.curvatureAt i z := by
    change evaluate (tangentChart i).domain z
      ((Complex.I / (2*(Real.pi : ℂ))) • fs.lineTheta (tangentChart i)) =
      (scale : ℂ) • evaluate (tangentChart i).domain z (Complex.I • fs.lineTheta (tangentChart i))
    rw [map_smul,map_smul,smul_smul,scale,Complex.ofReal_inv,Complex.ofReal_mul,
      Complex.ofReal_ofNat,div_eq_inv_mul]
  rw [e,ratio,smul_smul,← Complex.ofReal_mul]
  have h : scale * (4*Real.pi) = 2 := by unfold scale; field_simp; ring
  rw [h,Complex.ofReal_ofNat]

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
