module

public import Oka.AnalyticPullbackPresentation

/-! Compatibility of a cone over two reduced maps can be read either on arbitrary common germs or on sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian AnalyticChart
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable {W : Type} [TopologicalSpace W] {D : Functions W}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of W)} {T : Thickening S D}
variable {i : TopCat.of W ⟶ TopCat.of X} {j : TopCat.of W ⟶ TopCat.of Z}
variable {l : Grauert.Map D A i} {k : Grauert.Map D C j}
variable (m : Layers.Lift T (unthick A) l) (n : Layers.Lift T (unthick C) k)
variable (d : Atlas D) (e : ∀ w : W, f (i w) = r (j w))
variable {δ : ℂ →+* Coeff S ⊤}

def Cone : Prop :=
  ∀ w : W, Compatible u v a c (arrow u v a c e w) (pullAt m w) (pullAt n w)

include e in
omit [T2Space Y] in
theorem commonOpen (U : Opens Y) :
    pre j (pre r U) ≤ pre i (pre f U) :=
  fun w h => show f (i w) ∈ U from by rw [e]; exact h

def SectionCone : Prop :=
  ∀ (U : Opens Y) (s : Coeff B.R U),
    ρ S (commonOpen (f := f) (i := i) (r := r) (j := j) e U)
      (pull m.σ (pre f U) (pull u.ringMap U s)) =
    pull n.σ (pre r U) (pull v.ringMap U s)

omit [T2Space Y] in
theorem cone_iff :
    Cone u v a c m n e ↔ SectionCone u v m n e := by
  constructor
  · intro h U s
    apply GermFamily.germ_ext
    intro w
    have t : r (j w.val) ∈ U := w.property
    have g : f (i w.val) ∈ U := commonOpen e U w.property
    refine (StalkRing.restrict S (commonOpen e U) w.property _).trans ?_
    refine (AnalyticEqualizer.iterate u m w.val U s g).symm.trans ?_
    exact (h w.val _ _ _ (from_section g s) (from_section t s)).trans
      (AnalyticEqualizer.iterate v n w.val U s t)
  intro h w F s t hs ht
  obtain ⟨U,g,z,rfl,k'⟩ := hs
  have t' : r (j w) ∈ U := by rw [← e]; exact g
  have ht' : Rep B (germ B.R t' z) F := ⟨U,t',z,rfl,k'⟩
  rw [ht.unique ht']
  refine (AnalyticEqualizer.iterate u m w U z g).trans ?_
  refine Eq.trans ?_ (AnalyticEqualizer.iterate v n w U z t').symm
  have h' : w ∈ pre j (pre r U) := t'
  exact (StalkRing.restrict S (commonOpen e U) h' _).symm.trans (congrArg (germ S h') (h U z))

include b in
omit [T2Space Y] in
theorem Cone.preserves (h : Cone u v a c m n e)
    (p : Preserves m δ a.scalars) : Preserves n δ c.scalars := by
  intro w z
  exact (scalar_eq u v a c b (arrow u v a c e w) (h w) z).symm.trans (p w z)
end Oka.Grauert.AnalyticPullback
