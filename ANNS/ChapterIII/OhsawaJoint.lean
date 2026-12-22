module

public import ANNS.ChapterIII.OhsawaConstraint
public import ANNS.ChapterIII.SmoothComplexHessian

/-! # ANNS III.2.192. Smoothness with respect to both point and tested vector. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {T : E → F} {L : E → ℝ} {w : E}

def constraint (f : H n → ℝ) (p : H n × H n) := (f p.1,del f p.1 p.2)

theorem del_joint (d : ContDiffAt ℝ ∞ f z) (v : H n) :
    ContDiffAt ℝ ∞ (fun p : H n × H n => del f p.1 p.2) (z,v) := by
  have e := ((smooth_lift d).fderiv_right (m := ∞) (by simp)).comp (z,v)
    (contDiffAt_fst (𝕜:=ℝ))
  exact ((e.clm_apply contDiffAt_snd).sub
    (contDiffAt_const.mul (e.clm_apply ((contDiffAt_const (c:=Complex.I)).smul contDiffAt_snd)))).div_const _

theorem constraint_near (d : Near ⊤ f z) (v : H n) : Near ⊤ (constraint f) (z,v) := by
  filter_upwards [(continuousAt_fst (p:=(z,v))).eventually d] with y hy
  exact (hy.comp y contDiffAt_fst).prodMk (del_joint hy y.2)

theorem Q_smooth {P : H n → OneOne.Mat n} (d : NormalCoordinates.Smooth P z) (v : H n) :
    ContDiffAt ℝ ∞ (fun p : H n × H n => Q (P p.1) p.2) (z,v) := by
  have i (j : Fin n) : ContDiffAt ℝ ∞ (fun p : H n × H n => p.2 j) (z,v) :=
    contDiffAt_pi.mp contDiffAt_snd j
  apply Complex.reCLM.contDiff.contDiffAt.comp (z,v)
  simp only [h_matrix,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def]
  refine ContDiffAt.sum (fun j _ => (i j).mul ?_)
  refine ContDiffAt.sum (fun k _ => ((d j k).comp (z,v) contDiffAt_fst).mul ?_)
  exact Complex.conjCLE.contDiff.contDiffAt.comp _ (i k)

theorem levi_smooth (d : ContDiffAt ℝ ∞ f z) (v : H n) :
    ContDiffAt ℝ ∞ (fun p : H n × H n => Q (Strict.matrix f p.1) p.2) (z,v) :=
  Q_smooth (hessian_smooth d) v

end ANNS.ChapterIII.Ohsawa.Hartogs

