module

public import ANNS.ChapterIII.RealRestriction
public import ANNS.ChapterIII.RealChernForm

/-! # ANNS III.2.22. Real smooth functions, their zero-forms and dᶜ -/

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

def SmoothReal (U : Opens X) (f : X → ℝ) : Prop :=
  ∀ a : P.Inside U, ContDiffOn ℝ ∞ (f ∘ a.val.e.symm) a.val.domain

namespace SmoothReal

variable {P} {f g : X → ℝ} (hf : P.SmoothReal U f)

include hf in
theorem complex : P.SmoothOn U (fun x ↦ (f x : ℂ)) := by
  intro a
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hf a)

def zeroForm : P.RealForms U 0 :=
  ⟨hf.complex.form.val,hf.complex.form.change,fun a ↦ by
    refine ⟨total_mem (scalar_degree (hf.complex.read a)) rfl,?_⟩
    change cbar _ (scalar _ (hf.complex.read a)) = scalar _ (hf.complex.read a)
    rw [cbar_scalar]
    apply congrArg
    apply scalar_ext
    intro z hz
    change star ((hf.complex.read a).val z) = _
    rw [hf.complex.read_eq _ hz,Complex.star_def,Complex.conj_ofReal]⟩

def dC : P.RealForms U 1 := by
  refine ⟨fun a ↦ dc (direction a.val.domain) (hf.zeroForm.val a),?_,?_⟩
  · intro a b ha hb e
    dsimp only
    rw [hf.zeroForm.property.1 a b ha hb e]
    exact ((a.substitution b e).pullForm_dc _).symm
  · intro a
    exact ⟨dc_total (scalar_degree (hf.complex.read a)),dc_real (hf.zeroForm.property.2 a).2⟩

include hf in
theorem smaller (e : T ≤ U) : P.SmoothReal T f := fun a ↦ hf ⟨a.val,a.property.trans e⟩

theorem zero_restrict (e : T ≤ U) :
    P.realRes 0 e hf.zeroForm = (hf.smaller e).zeroForm := rfl

theorem dc_restrict (e : T ≤ U) :
    P.realRes 1 e hf.dC = (hf.smaller e).dC := rfl

end SmoothReal

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
