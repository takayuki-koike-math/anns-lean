module

public import ANNS.ChapterII.FreeExactAtFrame
public import ANNS.ChapterII.FreeExactKernelStalk

/-! # ANNS II.3.103, II.3.108. Finite locally free kernels over locally ringed spaces, with a criterion on arbitrary ringed spaces. -/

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

variable {C : ShortComplex (Modules.Mod X)} (h : C.ShortExact)
    (h₂ : FiniteLocallyFree C.X₂) (h₃ : FiniteLocallyFree C.X₃)

include h h₂ h₃ in
theorem kernel_frame (x : X) {I : Type u} [Fintype I]
    (e : Module.Basis I (X.presheaf.stalk x) (stalk C.X₁ x)) :
    ∃ (D : Opens X) (hd : x ∈ D) (p : FrameGerms.Data C.X₁ D I), p.atPoint x hd = e := by
  have := h.epi_g
  obtain ⟨V,hv,K,hK,⟨q⟩⟩ := finite_iff_data.mp h₃ x
  let := Fintype.ofFinite K
  obtain ⟨T,k,b,ht,hb⟩ := InternalHom.finite_lift C.g q.v x hv
  obtain ⟨U,_,hu,v,he⟩ := StalkHom.common_reps ht (fun i ↦ e i)
  have hx : x ∈ U ⊓ T := ⟨hu,ht⟩
  have hs := (combined_iff h v q k b hb hx).mpr ((atFrame_basis _ _).mpr
    ⟨e,fun i ↦ (he i).symm⟩)
  obtain ⟨D,l,hd,hs'⟩ := persist h₂ _ hx hs
  let m : D ≤ U := l.trans inf_le_left
  have hy (y : X) (h' : y ∈ D) := (atFrame_basis v (m h')).mp
    ((combined_iff h v q k b hb (l h')).mp (hs' y h'))
  choose a ha using hy
  let p : FrameGerms.Data C.X₁ D I := {
    v i := resM m (v i)
    atPoint := a
    agree y h' i := (ha y h' i).trans (germ_res m _ h').symm }
  exact ⟨D,hd,p,DFunLike.ext _ _ (fun i ↦ (ha x hd i).trans (he i))⟩

include h h₂ h₃ in
theorem kernel_iff :
    FiniteLocallyFree C.X₁ ↔ ∀ x : X,
      Module.Free (X.presheaf.stalk x) (stalk C.X₁ x) := by
  refine ⟨fun hf ↦ StalkBasis.locally_free hf.locallyFree,fun hf ↦ finite_iff_data.mpr ?_⟩
  intro x
  have := hf x
  have := (kernel_at h h₂ h₃ x).2
  let e := Module.Free.chooseBasis (X.presheaf.stalk x) (stalk C.X₁ x)
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex (X.presheaf.stalk x) (stalk C.X₁ x))
  obtain ⟨D,hd,p,_⟩ := kernel_frame h h₂ h₃ x e
  exact ⟨D,hd,_,inferInstance,⟨p⟩⟩

include h h₂ h₃ in
theorem kernel_locallyFree [∀ x : X, IsLocalRing (X.presheaf.stalk x)] :
    FiniteLocallyFree C.X₁ :=
  (kernel_iff h h₂ h₃).mpr (fun x ↦ kernel_free h h₂ h₃ x)

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
