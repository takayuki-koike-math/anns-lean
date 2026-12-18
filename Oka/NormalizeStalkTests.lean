module

public import Oka.NormalizeTestEquiv
public import Oka.NormalizeDescentLaws

/-! Testing the two stalks respectively on the whole base and on the regular part. -/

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

def baseTest (A : Functions X) : Test A.R univ where
  fn := sectionFn A
  ev := A.ev
  app s x := sectionFn_apply s x.property
  res i s x h := by rw [sectionFn_apply _ h,sectionFn_apply _ (i h),A.res]
  ext := by
    intro U s t e
    apply A.ext
    intro x
    rw [← sectionFn_apply s x.property,← sectionFn_apply t x.property]
    exact e _ x.property trivial

def imageTest (a : Atlas A) : Test (imageRing A) (reg A) where
  fn _ := descend a
  ev {U} x := imageVal (U := U) ⟨lift a x.val,lift_mem a x.property⟩
  app s x := descend_apply a s x.property
  res i s _ hx := descend_res a s i hx
  ext e := descend_ext a e

theorem base_eq (h : p ∈ U) (k : p ∈ D) {s : Coeff A.R U} {t : Coeff A.R D} :
    germ A.R h s = germ A.R k t ↔ sectionFn A U s =ᶠ[𝓝 p] sectionFn A D t := by
  simpa only [nhdsWithin_univ,baseTest] using (baseTest A).eq (s := s) (t := t) h k

theorem image_eq (a : Atlas A) (h : p ∈ U) (k : p ∈ D)
    {s : Coeff (imageRing A) U} {t : Coeff (imageRing A) D} :
    germ (imageRing A) h s = germ (imageRing A) k t ↔
      descend a s =ᶠ[𝓝[reg A] p] descend a t :=
  (imageTest a).eq h k
end Oka.Grauert.Normalize
