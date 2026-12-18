module

public import Oka.NormalizeConductorStalk

/-! Representatives of weak germs in the actual stalk of the normalization algebra. -/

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

/-- A function on the regular locus representing a specified weak stalk element. -/
def RepresentsWeak (a : Atlas A) (z : imageStalk A p) (f : X → ℂ) : Prop :=
  ∃ (U : Opens X) (h : p ∈ U) (s : Coeff (imageRing A) U),
    germ (imageRing A) h s = z ∧ f =ᶠ[𝓝[reg A] p] descend a s

variable {a : Atlas A} {z w : imageStalk A p}

theorem RepresentsWeak.mul (t : RepresentsWeak a z f) (k : RepresentsWeak a w g) :
    RepresentsWeak a (z * w) (f * g) := by
  obtain ⟨U,hu,s,rfl,hs⟩ := t
  obtain ⟨D,hd,r,rfl,hr⟩ := k
  let V := U ⊓ D
  have hv : p ∈ V := ⟨hu,hd⟩
  have i : V ≤ U := inf_le_left
  have j : V ≤ D := inf_le_right
  refine ⟨V,hv,ρ (imageRing A) i s * ρ (imageRing A) j r,?_,?_⟩
  · rw [map_mul,StalkRing.restrict,StalkRing.restrict]
  filter_upwards [hs,hr,(V.isOpen.eventually_mem hv).filter_mono nhdsWithin_le_nhds]
    with x h1 h2 hx
  rw [Pi.mul_apply,h1,h2,← descend_res a s i hx,← descend_res a r j hx,
    descend_apply a _ hx,descend_apply a _ hx,descend_apply a _ hx,map_mul]

theorem RepresentsWeak.scalar (a : Atlas A) (h : p ∈ U) (s : Coeff A.R U) :
    RepresentsWeak a (scalarAt A p (germ A.R h s)) (sectionFn A U s) :=
  ⟨U,h,_,(scalarAt_germ h s).symm,
    ((U.isOpen.eventually_mem h).mono fun _ hx => (descend_scalar a s hx).symm).filter_mono
      nhdsWithin_le_nhds⟩

theorem RepresentsWeak.range_iff (t : RepresentsWeak a z f) :
    z ∈ Set.range (scalarAt A p) ↔ ∃ g, Hol A p g ∧ g =ᶠ[𝓝[reg A] p] f := by
  obtain ⟨U,h,s,rfl,e⟩ := t
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨V,_,hv,b,rfl⟩ := StalkRing.repr r h
    exact ⟨_,sectionFn_hol (A := A) b hv,((scalar_germ_iff a hv h b s).mp hr).trans e.symm⟩
  rintro ⟨g,⟨V,hv,b,k⟩,eg⟩
  refine ⟨germ A.R hv b,(scalar_germ_iff a hv h b s).mpr
    (EventuallyEq.trans ?_ (eg.trans e))⟩
  filter_upwards [(V.isOpen.eventually_mem hv).filter_mono nhdsWithin_le_nhds] with x hx
  exact (sectionFn_apply b hx).trans (k _)
end Oka.Grauert.Normalize
