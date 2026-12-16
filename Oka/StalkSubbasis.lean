module

public import Oka.MinimalFrames
public import Oka.FrameLocus

/-! Finitely many subtuples of a given generating family detect local freeness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


include D in
theorem basis_of_minimal (v : I → G c M p) (h : FreeNear M p (Fintype.card I))
    (hv : generates c M p v) : Function.Bijective (synthesized c M p v) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  obtain ⟨U,hp,L,fL,hL,⟨u⟩⟩ := h
  have hu := frame_basis c M p (frame_of_iso u) hp
  let w := Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ hu).symm
  let e := (w.reindex (Fintype.equivOfCardEq hL)).equivFun
  let d := synthesized c M p v
  have hd : Function.Surjective d := (onto_iff c M p v).mpr hv
  have he : Function.Injective (e.toLinearMap.comp d) :=
    Module.End.injective_of_surjective _ _ (e.surjective.comp hd)
  exact ⟨fun _ _ h => he (congrArg e h),hd⟩

include hc

theorem subtuple (v : I → G c M p) (hM : M.IsFiniteType) (hv : generates c M p v) :
    ∃ (r : Fin (Fintype.card I + 1)) (u : Fin r.val → I),
      size D c M p = r.val ∧ generates c M p (v ∘ u) := by
  let w := project D c M p ∘ v
  obtain ⟨L,f,hf,hs,hi⟩ := exists_linearIndependent' ℂ w
  let _ := Fintype.ofInjective f hf
  have h : Submodule.span ℂ (Set.range w) = ⊤ := by
    rw [← Fintype.range_linearCombination,LinearMap.range_eq_top]
    exact columns_surjective D c M p b hc v hv
  rw [h] at hs
  have e := finrank_span_eq_card hi
  rw [hs,finrank_top] at e
  let r : Fin (Fintype.card I + 1) :=
    ⟨Fintype.card L,Nat.lt_succ_of_le (Fintype.card_le_of_injective f hf)⟩
  let t := (Fintype.equivFin L).symm
  refine ⟨r,f ∘ t,e,generate_of_columns D c M p b _ hM ?_⟩
  change Function.Surjective (Fintype.linearCombination ℂ ((w ∘ f) ∘ t))
  rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,
    Set.range_comp,t.surjective.range_eq,Set.image_univ,hs]

theorem subbasis (v : I → G c M p) (hM : Coherent S M) (hv : generates c M p v) :
    FlatAt D c M p ↔ ∃ (r : Fin (Fintype.card I + 1)) (u : Fin r.val → I),
      Function.Bijective (synthesized c M p (v ∘ u)) := by
  rw [flat_iff D c M p b hM]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨r,u,e,hu⟩ := subtuple D c M p b hc v hM.1 hv
    have he := (Fintype.card_fin r.val).trans (e.symm.trans (size_of_near D c M p b hc hk))
    exact ⟨r,u,basis_of_minimal D c M p _ (he.symm ▸ hk) hu⟩
  · rintro ⟨r,u,hu⟩
    exact ⟨_,near_of_basis c M p _ hM hu⟩

end Oka.Grauert.LocalRank
