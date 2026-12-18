module

public import Oka.NormalizeBaseStalk
public import Oka.WeakLocal

/-! The direct image stalk in any model, with actual weak classes on each representative. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

variable [FiniteDimensional ℂ V] (m : Model A Z u v p) (a : Atlas A)
include m a

/-- Direct coordinate description of the ring stalk of the direct image. -/
theorem Model.image_comparison :
    ∃ c : stalk (imageRing A) p ≃+* Third.WeakLocal Z (u p), ∀ (U : Opens X) (hp : p ∈ U)
      (s : Coeff (imageRing A) U), (c (germ (imageRing A) hp s)).val =
        ((descend a s ∘ v) : Germ (𝓝[Third.smooth Z] (u p)) ℂ) := by
  apply (imageTest a).equiv m.from_reg m.to_reg (m.inverse.filter_mono nhdsWithin_le_nhds)
    (Third.weakSubring Z (u p)).subtype Subtype.val_injective
  · intro U h s
    exact ⟨Third.weakClass (m.weak_iff.mp (descend_weak a s h)),rfl⟩
  intro x
  obtain ⟨g,hg,rfl⟩ := Third.weak_surj x
  obtain ⟨L,hl,ho,hp⟩ := mem_nhds_iff.mp (m.weak_coord hg).near
  let U : Opens X := ⟨L,ho⟩
  obtain ⟨s,e⟩ := realize_section (U := U) (A := A) (f := g ∘ u) (fun _ h => hl h)
  refine ⟨U,hp,s,Germ.coe_eq.mpr ?_⟩
  have i : 𝓝[Third.smooth Z] (u p) ≤ 𝓝[Z] (u p) := nhdsWithin_mono _ (fun _ h => h.1)
  filter_upwards [near_test m.from_reg (show p ∈ U from hp),m.atPoint.right.filter_mono i,
    m.from_reg.eventually self_mem_nhdsWithin] with z hz he hr
  exact ((descend_apply a s hz).trans ((e ⟨_,lift_mem a hz⟩).trans
    ((lift_val a hr (hl hz)).trans (congrArg g he)))).symm

def Model.imageEquiv : stalk (imageRing A) p ≃+* Third.WeakLocal Z (u p) :=
  (m.image_comparison a).choose

theorem Model.image_germ (h : p ∈ U) (s : Coeff (imageRing A) U) :
    (m.imageEquiv a (germ (imageRing A) h s)).val =
      ((descend a s ∘ v) : Germ (𝓝[Third.smooth Z] (u p)) ℂ) :=
  (m.image_comparison a).choose_spec U h s
end Oka.Grauert.Normalize
