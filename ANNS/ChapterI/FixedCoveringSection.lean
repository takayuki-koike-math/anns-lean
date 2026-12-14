module

public import ANNS.ChapterI.FlatMonodromy

/-! # I.8.68. A fixed point of covering monodromy extends uniquely to a section -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.MonodromySection

open scoped unitInterval

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) {x : X} (z : p ⁻¹' {x})

theorem endpoint_independent (h : ∀ a : FundamentalGroup X x,hp.monodromy a.asHom z=z)
    {y : X} (u v : Path.Homotopic.Quotient x y) :
    hp.monodromy u z=hp.monodromy v z := by
  apply (hp.monodromy_bijective u.symm).1
  rw [← hp.monodromy_trans_apply,← hp.monodromy_trans_apply]
  exact (h (FundamentalGroup.fromPath (u.trans u.symm))).trans
    (h (FundamentalGroup.fromPath (v.trans u.symm))).symm

theorem fixed_section [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : ∀ a : FundamentalGroup X x,hp.monodromy a.asHom z=z) :
    ∃! s : C(X,E), s x=z.val ∧ p ∘ s=id := by
  refine hp.isLocalHomeomorph.existsUnique_continuousMap_lifts (ContinuousMap.id X) x z.val
    z.property (fun γ hγ ↦ ?_) (fun γ δ Γ Δ hγ hδ hΓ hΔ pΓ pΔ he ↦ ?_)
  · obtain ⟨Γ,hΓ,h₀⟩ := hp.exists_path_lifts γ z.val (by rw [hγ]; exact Eq.symm z.property)
    exact ⟨Γ,h₀,hΓ⟩
  · let u : Path x (γ 1) := ⟨γ,hγ,rfl⟩
    let v : Path x (γ 1) := ⟨δ,hδ,he.symm⟩
    have hu := hp.monodromy_eq_apply_one (e := z) (γ := u) (Γ := Γ) pΓ hΓ
    have hv := hp.monodromy_eq_apply_one (e := z) (γ := v) (Γ := Δ) pΔ hΔ
    exact hu.symm.trans ((congrArg Subtype.val (endpoint_independent hp z h (.mk u) (.mk v))).trans hv)

theorem section_fixed (s : C(X,E)) (hs : s x=z.val) (he : p ∘ s=id)
    (a : FundamentalGroup X x) : hp.monodromy a.asHom z=z := by
  suffices ∀ v : Path.Homotopic.Quotient x x, hp.monodromy v z=z from this a.asHom
  intro v
  induction v using Quotient.inductionOn with
  | _ γ =>
    let Γ : C(I,E) := s.comp γ.toContinuousMap
    have hΓ : p ∘ Γ=γ := by
      change p ∘ s ∘ γ=γ
      rw [← comp_assoc,he,id_comp]
    have h₀ : Γ 0=z.val := (congrArg s γ.source).trans hs
    have h₁ : Γ 1=z.val := (congrArg s γ.target).trans hs
    exact Subtype.ext ((hp.monodromy_eq_apply_one (e := z) (γ := γ) (Γ := Γ) hΓ h₀).trans h₁)

end ANNS.MonodromySection
