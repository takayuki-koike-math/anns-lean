module

public import ANNS.ChapterIII.RealZeroValues

/-! # ANNS III.2.22. Local constancy and closed real zero-forms -/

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

open Bidegree.WithFrame.Connection

variable {P} {f : X → ℝ}

theorem SmoothReal.of_local (h : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x) :
    P.SmoothReal U f := by
  intro a z hz
  have c : ContDiffAt ℝ ∞ (fun _ : H a.val.dim ↦ f (a.val.e.symm z)) z := contDiffAt_const
  refine ContDiffAt.contDiffWithinAt (c.congr_of_eventuallyEq ?_)
  exact (a.val.e.continuousAt_symm hz.1).eventually (h _ (a.property (a.val.from_domain hz)))

theorem SmoothReal.closed_local (hf : P.SmoothReal U f)
    (h : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x) : P.realD U 0 hf.zeroForm = 0 := by
  apply Subtype.ext
  funext a
  apply (derivative_zero_iff (hf.complex.read a)).mpr
  intro z hz
  have he : (hf.complex.read a).val =ᶠ[𝓝 z] fun _ ↦ (f (a.val.e.symm z) : ℂ) := by
    filter_upwards [a.val.domain.isOpen.mem_nhds hz,
      (a.val.e.continuousAt_symm hz.1).eventually
        (h _ (a.property (a.val.from_domain hz)))] with w hw he
    rw [hf.complex.read_eq _ hw,he]
  rw [he.fderiv_eq,fderiv_const_apply]

theorem realValue_local (v : P.RealForms U 0) (hv : P.realD U 0 v = 0)
    (hu : x ∈ U) : ∀ᶠ y in 𝓝 x, realValue v y = realValue v x := by
  obtain ⟨a,ha⟩ := P.displays_cover x
  let b : P.Inside U := ⟨a.cut U,a.cut_in U⟩
  have hx : x ∈ b.val.base := ⟨ha,hu⟩
  obtain ⟨f,hf⟩ := total_zero (v.property.2 b).1
  have h : d (direction _) (scalar _ f) = 0 := by
    rw [hf]
    exact congrArg (fun w : P.RealForms U 1 ↦ w.val b) hv
  have he := (b.val.e.continuousAt (b.val.source hx)).eventually
    (closed_scalar_local f h (b.val.to_domain hx))
  filter_upwards [b.val.base.isOpen.mem_nhds hx,he] with y hy e
  have val {u} (hu : u ∈ b.val.base) : (realValue v u : ℂ) = f.val (b.val.e u) := by
    simpa only [b.val.e.left_inv (b.val.source hu)] using
      realValue_read v b hf (b.val.to_domain hu)
  exact Complex.ofReal_injective ((val hy).trans (e.trans (val hx).symm))

theorem SmoothReal.equal {g : X → ℝ} (hf : P.SmoothReal U f) (hg : P.SmoothReal U g) :
    hf.zeroForm = hg.zeroForm ↔ EqOn f g U := by
  constructor
  · intro h x hx
    obtain ⟨a,ha⟩ := P.displays_cover x
    let b : P.Inside U := ⟨a.cut U,a.cut_in U⟩
    have hb : x ∈ b.val.base := ⟨ha,hx⟩
    have h₀ : Connection.scalar _ (hf.complex.read b) = Connection.scalar _ (hg.complex.read b) :=
      congrArg (fun w : P.RealForms U 0 ↦ w.val b) h
    have h₁ := congrArg (fun t : Scalar b.val.domain ↦ t.val (b.val.e x)) (scalar_inj h₀)
    rw [hf.complex.read_eq _ (b.val.to_domain hb),hg.complex.read_eq _ (b.val.to_domain hb),
      b.val.e.left_inv (b.val.source hb)] at h₁
    exact Complex.ofReal_injective h₁
  · intro h
    apply Subtype.ext
    funext a
    change Connection.scalar _ (hf.complex.read a) = Connection.scalar _ (hg.complex.read a)
    apply congrArg
    apply scalar_ext
    intro z hz
    rw [hf.complex.read_eq _ hz,hg.complex.read_eq _ hz,h (a.property (a.val.from_domain hz))]

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
