module

public import ANNS.ChapterIII.NemirovskiLocalForm
public import ANNS.ChapterIII.NemirovskiProfile

/-! # ANNS III.2.191. The forms of a real potential in all displays, with support controlled by its first derivative. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2210000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5300
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold Bundle
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection OneOne Levi
open scoped ComplexOrder ComplexConjugate TensorProduct
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {r n : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)]
variable (P : Presentation A V r) {b : A.Pure 2} (g : Fundamental.Metric b)
variable {ψ : X → ℝ} {c : OpenPartialHomeomorph X (H n)} {z : H n}
variable {K : Set X} {a : ℝ}
open Hodge MeasureTheory HodgeVolume

def SmoothReal (A : Atlas X) (ψ : X → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃c : OpenPartialHomeomorph X (H n)⦄, A.Admits ⟨n,c⟩ →
    ∀ z ∈ c.target, ContDiffAt ℝ ∞ (ψ ∘ c.symm) z

variable (h : SmoothReal A ψ)

theorem SmoothReal.comp {u : ℝ → ℝ} (k : ContDiff ℝ ∞ u) (h : SmoothReal A ψ) :
    SmoothReal A (u ∘ ψ) :=
  fun _ _ d z hz => k.contDiffAt.comp z (h d _ hz)

theorem complex_smooth (h : SmoothReal A ψ) :
    P.SmoothOn ⊤ (fun x => (ψ x : ℂ)) := by
  intro e z hz
  exact (Hypersurface.smooth_lift (h e.val.admitted _ hz.1)).contDiffWithinAt

def antiForm (h : SmoothReal A ψ) : P.BaseForm ⊤ where
  val e := first ((complex_smooth P h).read e)
  change e w he hw u := by
    let α := Hodge.part .anti (complex_smooth P h).form
    change Complex.I • α.val ⟨e,he⟩ = pull (e.substitution w u) (Complex.I • α.val ⟨w,hw⟩)
    rw [map_smul,α.change e w he hw u]

def fluxForm (h : SmoothReal A ψ) : P.BaseForm ⊤ where
  val e := flux ((complex_smooth P h).read e)
  change e w he hw u := by
    let α := antiForm P h
    let β := Hodge.part .hol α
    change α.val ⟨e,he⟩ * β.val ⟨e,he⟩ =
      pull (e.substitution w u) (α.val ⟨w,hw⟩ * β.val ⟨w,hw⟩)
    rw [map_mul,α.change e w he hw u,β.change e w he hw u]

theorem read_germ (e : P.Inside ⊤) {z : H e.val.dim} (hz : z ∈ e.val.domain) :
    ((complex_smooth P h).read e).val =ᶠ[𝓝 z] Hypersurface.lift (ψ ∘ e.val.e.symm) := by
  filter_upwards [e.val.domain.isOpen.mem_nhds hz] with y hy
  exact (complex_smooth P h).read_eq e hy

theorem profile_carried (a : ℝ) (n : ℕ) :
    Carried (fluxForm P (h.comp (profile_smooth a n))) (slab ψ a) := by
  intro e z hz hs
  apply flux_zero _ hz
  rw [(read_germ P (h.comp (profile_smooth a n)) e hz).fderiv_eq]
  have p := (h e.val.admitted _ hz.1).differentiableAt (by simp)
  have d := (profile_smooth a n).differentiable (by simp) ((ψ ∘ e.val.e.symm) z)
  have w : deriv (profile a n) ((ψ ∘ e.val.e.symm) z) = 0 :=
    profile_off n (fun v => hs (Ioo_subset_Icc_self v))
  have k : fderiv ℝ (profile a n) ((ψ ∘ e.val.e.symm) z) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [Plurisubharmonic.Chain.first_scalar,w,zero_mul]
    rfl
  change fderiv ℝ (Hypersurface.lift (profile a n ∘ (ψ ∘ e.val.e.symm))) z = 0
  rw [Hypersurface.lift_diff (d.comp z p),fderiv_comp z d p,
    k]
  simp

end ANNS.ChapterIII.Nemirovski


