module

public import ANNS.ChapterIII.OhsawaJoint

/-! # ANNS III.2.192. Submersivity of the joint boundary and tangency constraint. -/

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

theorem del_onto (d : DifferentiableAt ℝ f z) (r : fderiv ℝ f z ≠ 0) :
    Surjective (del f z) := by
  obtain ⟨v,hv⟩ : ∃ v, del f z v ≠ 0 := by
    by_contra! h
    exact partial_ne_zero d r (LinearMap.ext h)
  intro c
  exact ⟨(c/del f z v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩

theorem del_vertical (d : ContDiffAt ℝ ∞ f z) (v u : H n) :
    fderiv ℝ (fun p : H n × H n => del f p.1 p.2) (z,v) (0,u) = del f z u := by
  let B := fun p : H n × H n => del f p.1 p.2
  let i := fun w : H n => (z,w)
  let e := (del f z).toContinuousLinearMap.restrictScalars ℝ
  have hi : HasFDerivAt i (ContinuousLinearMap.inr ℝ (H n) (H n)) v :=
    (hasFDerivAt_const (𝕜:=ℝ) z v).prodMk (hasFDerivAt_id v)
  have a : HasFDerivAt B (fderiv ℝ B (i v)) (i v) :=
    ((del_joint d v).differentiableAt (by simp)).hasFDerivAt
  have eq := (a.comp v hi).unique (e.hasFDerivAt (x:=v))
  exact DFunLike.congr_fun eq u

theorem constraint_onto (d : ContDiffAt ℝ ∞ f z) (r : fderiv ℝ f z ≠ 0) (v : H n) :
    Surjective (fderiv ℝ (constraint f) (z,v)) := by
  have a := d.differentiableAt (by simp)
  have j := (del_joint d v).differentiableAt (by simp)
  have e := ((a.hasFDerivAt.comp (z,v) (hasFDerivAt_fst (𝕜:=ℝ))).prodMk
    j.hasFDerivAt).fderiv
  let B := fun p : H n × H n => del f p.1 p.2
  rintro ⟨s,t⟩
  obtain ⟨x,hx⟩ := Defining.submersion r s
  obtain ⟨y,hy⟩ := del_onto a r (t - fderiv ℝ B (z,v) (x,0))
  refine ⟨(x,0)+(0,y),?_⟩
  simp only [Function.comp_apply] at e
  unfold constraint
  rw [e]
  apply Prod.ext
  · change fderiv ℝ f z (x+0) = s
    rwa [add_zero]
  · change fderiv ℝ B (z,v) ((x,0)+(0,y)) = t
    rw [map_add,show fderiv ℝ B (z,v) (0,y) = _ from del_vertical d v y,hy,add_comm,sub_add_cancel]

end ANNS.ChapterIII.Ohsawa.Hartogs

