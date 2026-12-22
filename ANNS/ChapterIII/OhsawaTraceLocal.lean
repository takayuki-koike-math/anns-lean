module

public import ANNS.ChapterIII.OhsawaCompactTrace

/-! # ANNS III.2.193(i). Linearity, locality and smoothness for the Levi trace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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
open QConvexity.Flatten
variable {a r c : ℝ}

theorem real_cont (d : A.RealCOn ∞ ψ univ) : Continuous ψ :=
  continuous_iff_continuousAt.mpr fun x => (d x trivial).continuousAt

theorem center_smooth (b : A.Pure n) (d : A.RealCOn ∞ ψ univ) (x : X) :
    ContDiffAt ℝ 2 (ψ ∘ (b.coord x).symm) (b.coord x x) :=
  ((Atlas.realC_iff (b.admitted x) (b.mem x)).mp (d x trivial)).of_le (by simp)

theorem real_add (d : A.RealCOn ∞ ψ univ) (e : A.RealCOn ∞ φ univ) :
    A.RealCOn ∞ (ψ + φ) univ := by
  intro x h
  have u : ContDiffAt ℝ ∞ (ψ ∘ (A.chart x).e.symm) ((A.chart x).e x) := d x h
  have v : ContDiffAt ℝ ∞ (φ ∘ (A.chart x).e.symm) ((A.chart x).e x) := e x h
  exact u.add v

theorem real_mul (d : A.RealCOn ∞ ψ univ) (e : A.RealCOn ∞ φ univ) :
    A.RealCOn ∞ (ψ * φ) univ := by
  intro x h
  have u : ContDiffAt ℝ ∞ (ψ ∘ (A.chart x).e.symm) ((A.chart x).e x) := d x h
  have v : ContDiffAt ℝ ∞ (φ ∘ (A.chart x).e.symm) ((A.chart x).e x) := e x h
  exact u.mul v

theorem real_smul (d : A.RealCOn ∞ ψ univ) (t : ℝ) :
    A.RealCOn ∞ (t • ψ) univ := real_mul (const_smooth A t) d

theorem trace_sum (d : A.RealCOn ∞ ψ univ) (e : A.RealCOn ∞ φ univ) (x : X) :
    traceLevi g (ψ + φ) x = traceLevi g ψ x + traceLevi g φ x :=
  (congrArg (traceForm (g.val x)) (Strict.matrix_add
    (center_smooth b d x) (center_smooth b e x))).trans (trace_add _ _ _)

theorem trace_scale (d : A.RealCOn ∞ ψ univ) (t : ℝ) (x : X) :
    traceLevi g (t • ψ) x = t * traceLevi g ψ x :=
  (congrArg (traceForm (g.val x)) (Strict.matrix_smul (center_smooth b d x) t)).trans
    (trace_smul _ _ _)

theorem levi_local (b : A.Pure n) (h : ψ =ᶠ[𝓝 x] φ) : levi b ψ x = levi b φ x := by
  have a := h.comp_tendsto ((b.coord x).tendsto_symm (b.mem x))
  have m : Hypersurface.lift (ψ ∘ (b.coord x).symm) =ᶠ[𝓝 (b.coord x x)]
      Hypersurface.lift (φ ∘ (b.coord x).symm) :=
    a.mono fun _ eq => congrArg Complex.ofReal eq
  ext i j : 1
  rw [levi,levi,Strict.matrix,Strict.matrix,Levi.hessian_apply,Levi.hessian_apply]
  have e : (fun z => Wirtinger.Db (Hypersurface.lift (ψ ∘ (b.coord x).symm)) z (OneOne.e j)) =ᶠ[𝓝 (b.coord x x)]
      (fun z => Wirtinger.Db (Hypersurface.lift (φ ∘ (b.coord x).symm)) z (OneOne.e j)) := by
    filter_upwards [m.fderiv (𝕜:=ℝ)] with z u
    rw [Wirtinger.Db,Wirtinger.Db,u]
  rw [Wirtinger.D,Wirtinger.D,e.fderiv_eq (𝕜:=ℝ)]

theorem trace_local (h : ψ =ᶠ[𝓝 x] φ) : traceLevi g ψ x = traceLevi g φ x :=
  congrArg _ (levi_local b h)

theorem trace_zero (x : X) : traceLevi g (fun _ => 0) x = 0 := by
  change traceForm (g.val x) (Strict.matrix (fun _ => (0:ℝ)) (b.coord x x)) = 0
  rw [constant_matrix,traceForm,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re]

end ANNS.ChapterIII.Ohsawa.Hartogs
