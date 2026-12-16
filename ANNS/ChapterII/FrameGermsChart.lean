module

public import ANNS.ChapterII.FrameGermsAssembly

/-! # ANNS II.3.103. Produce the actual local frame and its coefficients on every smaller open. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FrameGerms

open Modules Descent Descent.Frame Twist.LocalCoordinates
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D W : Opens X}
    {M N : Modules.Mod X} {x : X} {I : Type u} [Fintype I]

namespace Data
variable (p : Data M U I)

def iso (k : V ≤ U) : (I → R X V) ≃ₗ[R X V] sec M V :=
  LinearEquiv.ofBijective (p.combine k) ⟨p.combine_injective k,p.combine_surjective k⟩

theorem iso_res (k : V ≤ U) (l : T ≤ V) (s : sec M V) :
    (p.iso (l.trans k)).symm (resM l s) = resR l ∘ (p.iso k).symm s := by
  apply (p.iso _).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (congrArg (resM l) ((p.iso k).apply_symm_apply s).symm).trans
    (p.combine_res k l ((p.iso k).symm s))

def chart : InternalHom.Chart M U I where
  coord k := (p.iso k).symm
  res k l s := congrFun (p.iso_res k l s)

theorem chart_basis (k : V ≤ U) (j : I) :
    p.chart.basis k j = resM k (p.v j) := by
  change (∑ i, (if i = j then (1 : R X V) else 0) • resM k (p.v i)) = _
  simp [ite_smul]

theorem chart_coord (k : V ≤ U) (s : sec M V) (hx : x ∈ V) (i : I) :
    germR hx (p.chart.coord k s i) = (p.atPoint x (k hx)).repr (germ M hx s) i := by
  rw [← p.germ_coord k hx]
  have he : p.combine k (p.chart.coord k s) = s := (p.iso k).apply_symm_apply s
  rw [he]

end Data

theorem chart_iff (v : I → sec M U) :
    (∃ e : InternalHom.Chart M U I, e.basis le_rfl = v) ↔
      ∀ x : X, ∀ hx : x ∈ U, ∃ b : Module.Basis I (X.presheaf.stalk x) (stalk M x),
        ∀ i, b i = germ M hx (v i) := by
  constructor
  · rintro ⟨e,rfl⟩ x hx
    exact ⟨_,(ofChart e).agree x hx⟩
  · intro he
    choose b hb using he
    let p : Data M U I := ⟨v,b,hb⟩
    exact ⟨p.chart,funext fun i ↦ (p.chart_basis le_rfl i).trans (Framing.resM_id _)⟩

end ANNS.ChapterII.Ringed.FrameGerms
