module

public import Oka.NormalizeCanonical

/-! Pointwise normality and recognition of germs coming from the base. -/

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

/-- Normality at a single point via extension of weak functions. -/
def NormalAt (A : Functions X) (p : X) : Prop :=
  ∀ f, Weak A p f → ∃ g, Hol A p g ∧ f =ᶠ[𝓝[reg A] p] g

theorem normal_iff_at : Normal A ↔ ∀ x, NormalAt A x := Iff.rfl

theorem weak_represent (a : Atlas A) (h : Weak A p f) :
    ∃ (U : Opens X) (_ : p ∈ U) (s : Coeff (imageRing A) U), f =ᶠ[𝓝[reg A] p] descend a s := by
  obtain ⟨L,hl,ho,hp⟩ := mem_nhds_iff.mp h.near
  let U : Opens X := ⟨L,ho⟩
  obtain ⟨s,e⟩ := realize_section (U := U) (A := A) (f := f) (fun _ h => hl h)
  refine ⟨U,hp,s,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [U.isOpen.eventually_mem (show p ∈ U from hp)] with x hx hr
  exact ((descend_apply a s hx).trans ((e ⟨_,lift_mem a hx⟩).trans
    (lift_val a hr (hl hx)))).symm

theorem scalar_germ_iff (a : Atlas A) (h : p ∈ U) (k : p ∈ D)
    (r : Coeff A.R U) (s : Coeff (imageRing A) D) :
    scalarAt A p (germ A.R h r) = germ (imageRing A) k s ↔
      sectionFn A U r =ᶠ[𝓝[reg A] p] descend a s := by
  rw [scalarAt_germ,image_eq a h k]
  have e : descend a (U := U) (pull (projectionMap A).ringMap U r) =ᶠ[𝓝[reg A] p]
      sectionFn A U r :=
    ((U.isOpen.eventually_mem h).mono fun _ hx => descend_scalar a r hx).filter_mono
      nhdsWithin_le_nhds
  exact ⟨fun t => e.symm.trans t,e.trans⟩
end Oka.Grauert.Normalize
