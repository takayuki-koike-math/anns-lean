module

public import ANNS.ChapterII.FreeExactBasis
public import ANNS.ChapterII.FreeExactFiniteType

/-! # ANNS II.3.103, II.3.108. Extensions by locally free sheaves with finite locally free quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Sequence

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

open Family
variable {C : ShortComplex (Modules.Mod X)} {K : Type u}

theorem middle_basis (h : C.ShortExact) (p : FrameGerms.Data C.X₁ U I)
    (q : FrameGerms.Data C.X₃ V K) [Finite K] (hu : x ∈ U) (hv : x ∈ V) :
    ∃ D : Opens X, x ∈ D ∧ Nonempty (FrameGerms.Data C.X₂ D (I ⊕ K)) := by
  have := h.epi_g
  obtain ⟨D,k,b,hd,hb⟩ := InternalHom.finite_lift C.g q.v x hv
  exact ⟨U ⊓ D,⟨hu,hd⟩,⟨basis p q k b hb h⟩⟩

theorem locallyFree (h : C.ShortExact)
    (h₁ : Modules.LocallyFree C.X₁) (h₃ : FiniteLocallyFree C.X₃) : Modules.LocallyFree C.X₂ := by
  apply locally_free_iff.mpr
  intro x
  obtain ⟨U,hu,I,⟨p⟩⟩ := locally_free_iff.mp h₁ x
  obtain ⟨V,hv,K,hK,⟨q⟩⟩ := finite_iff_data.mp h₃ x
  obtain ⟨D,hd,b⟩ := middle_basis h p q hu hv
  exact ⟨D,hd,I ⊕ K,b⟩

theorem finiteLocallyFree (h : C.ShortExact)
    (h₁ : FiniteLocallyFree C.X₁) (h₃ : FiniteLocallyFree C.X₃) : FiniteLocallyFree C.X₂ :=
  finite_iff_finiteType.mpr ⟨locallyFree h h₁.locallyFree h₃,
    (Sequence.finiteType_iff h h₁.finiteType).mpr h₃.finiteType⟩

theorem cardinal_add [∀ y : X, Nontrivial (X.presheaf.stalk y)] (h : C.ShortExact)
    (h₁ : Modules.LocallyFree C.X₁) (h₃ : FiniteLocallyFree C.X₃) (x : X) :
    cardinal C.X₂ x = cardinal C.X₁ x + cardinal C.X₃ x := by
  obtain ⟨U,hu,I,⟨p⟩⟩ := locally_free_iff.mp h₁ x
  obtain ⟨V,hv,K,hK,⟨q⟩⟩ := finite_iff_data.mp h₃ x
  obtain ⟨D,hd,⟨b⟩⟩ := middle_basis h p q hu hv
  rw [cardinal_eq p hu,cardinal_eq q hv,cardinal_eq b hd]
  rfl

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
