module

public import ANNS.ChapterIII.RemovableRealParts

/-! # ANNS III.2.94. A complex-valued pluriharmonic function extends uniquely exactly under local boundedness. -/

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
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

open Plurisubharmonic.Envelope

open Removal

theorem PluriharmonicOn.global_continuous (hf : A.PluriharmonicOn f univ) :
    Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x trivial).continuousAt

theorem lemma_2_94_pluriharmonic (he : A.Pluripolar E) (hc : IsClosed E)
    (hf : A.PluriharmonicOn f Eᶜ) (hb : BoundedNear E f) :
    ∃! g : X → ℂ, A.PluriharmonicOn g univ ∧ EqOn g f Eᶜ := by
  obtain ⟨p,hp,ep⟩ := extend_real (r := fun x ↦ (f x).re) he hc
    (fun _ hz ↦ (pluri_parts.mp (hf _ hz)).1) (hb.mono (fun _ ↦ Complex.abs_re_le_norm _))
  obtain ⟨q,hq,eq⟩ := extend_real (r := fun x ↦ (f x).im) he hc
    (fun _ hz ↦ (pluri_parts.mp (hf _ hz)).2) (hb.mono (fun _ ↦ Complex.abs_im_le_norm _))
  let g := (fun y ↦ (p y : ℂ)) + Complex.I • (fun y ↦ (q y : ℂ))
  have hg : A.PluriharmonicOn g univ := fun x hx ↦ (hp x hx).add ((hq x hx).smul Complex.I)
  have heq : EqOn g f Eᶜ := by
    intro y hy
    simp only [g,Pi.add_apply,Pi.smul_apply,ep hy,eq hy,smul_eq_mul]
    rw [mul_comm,Complex.re_add_im]
  exact ⟨g,⟨hg,heq⟩,fun v hv ↦ Continuous.ext_on he.dense_compl
    hv.1.global_continuous hg.global_continuous (hv.2.trans heq.symm)⟩

theorem bounded_near_of_continuous (hf : Continuous f) (E : Set X) : BoundedNear E f := by
  intro x _
  refine ⟨‖f x‖+1,?_⟩
  exact ((hf.norm.continuousWithinAt (x := x) (s := Eᶜ)).eventually
    (gt_mem_nhds (by linarith : ‖f x‖ < ‖f x‖+1))).mono fun _ hy ↦ hy.le

theorem Pluripolar.removable_pluriharmonic_iff (he : A.Pluripolar E) (hc : IsClosed E)
    (hf : A.PluriharmonicOn f Eᶜ) :
    BoundedNear E f ↔ ∃! g : X → ℂ, A.PluriharmonicOn g univ ∧ EqOn g f Eᶜ := by
  refine ⟨lemma_2_94_pluriharmonic he hc hf,?_⟩
  rintro ⟨g,⟨hg,heq⟩,_⟩ x hx
  obtain ⟨C,hC⟩ := bounded_near_of_continuous hg.global_continuous E x hx
  refine ⟨C,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin] with y hy hy'
  rwa [← heq hy']

theorem Pluripolar.continuous_pluriharmonic (he : A.Pluripolar E) (hc : IsClosed E)
    (hf : A.PluriharmonicOn f Eᶜ) (h : Continuous f) : A.PluriharmonicOn f univ := by
  obtain ⟨g,⟨hg,heq⟩,_⟩ := lemma_2_94_pluriharmonic he hc hf (bounded_near_of_continuous h E)
  exact Continuous.ext_on he.dense_compl hg.global_continuous h heq ▸ hg

end Atlas

end ANNS.ChapterIII.ComplexGeometry
