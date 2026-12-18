module

public import Oka.NormalizeImageStalk

/-! The actual stalk map corresponds to the canonical inclusion into the weak algebra. -/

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

/-- The morphism of actual ring stalks induced by the normalization map. -/
abbrev scalarAt (A : Functions X) (p : X) : stalk A.R p →+* stalk (imageRing A) p :=
  ((TopCat.Presheaf.stalkFunctor RingCat.{0} (X := TopCat.of X) p).map
    (projectionMap A).ringMap.hom).hom

theorem scalarAt_germ (h : p ∈ U) (s : Coeff A.R U) :
    scalarAt A p (germ A.R h s) =
      germ (imageRing A) h (pull (projectionMap A).ringMap U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U p h (projectionMap A).ringMap.hom s

theorem descend_scalar (a : Atlas A) (s : Coeff A.R U) (hx : x ∈ U) :
    descend a (U := U) (pull (projectionMap A).ringMap U s) x = sectionFn A U s x := by
  rw [sectionFn_apply s hx]
  have t := (projectionMap A).ev s ⟨lift a x,lift_mem a hx⟩
  refine (descend_apply a _ hx).trans (t.trans ?_)
  exact congrArg (fun y : U => A.ev y s) (Subtype.ext (base_lift a x))

variable [FiniteDimensional ℂ V] (m : Model A Z u v p) (a : Atlas A)
include m

theorem Model.scalar (r : stalk A.R p) :
    m.imageEquiv a (scalarAt A p r) =
      algebraMap _ (Third.WeakLocal Z (u p)) (m.baseEquiv r) := by
  obtain ⟨U,_,h,s,rfl⟩ := StalkRing.repr r (show p ∈ (⊤ : Opens X) from trivial)
  obtain ⟨g,hg,e⟩ := Third.residue_surj (m.baseEquiv (germ A.R h s))
  have he := congrArg (Third.realize Z (u p)) e
  rw [Third.realize_apply,m.base_germ] at he
  rw [scalarAt_germ,← e,Third.scalar_germ]
  apply Subtype.ext
  rw [m.image_germ]
  apply Germ.coe_eq.mpr
  have i : 𝓝[Third.smooth Z] (u p) ≤ 𝓝[Z] (u p) := nhdsWithin_mono _ (fun _ h => h.1)
  filter_upwards [near_test m.from_reg h,(Germ.coe_eq.mp he).filter_mono i] with z hz ez
  exact (descend_scalar a s hz).trans ez.symm
end Oka.Grauert.Normalize
