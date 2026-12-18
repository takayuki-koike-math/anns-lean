module

public import Oka.AnalyticEqualizerSpace
public import Oka.GermFamilyGlue

/-! Agreement after precomposition from a possibly nonreduced source is tested on the germs of all sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEqualizer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {x : X} {y : Y} {I : Type}
variable {j k : TopCat.of X ⟶ TopCat.of Y} (g : Map A B j) (h : Map A B k)
variable {Z : Type} [TopologicalSpace Z] {C : Functions Z}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Z)} {T : Thickening S C}
variable {f : TopCat.of Z ⟶ TopCat.of X} {l : Map C A f}
variable (u : Layers.Lift T (unthick A) l) (t : ∀ z : Z, j (f z) = k (f z))

include t in
theorem subopen (U : Opens Y) : pre f (pre k U) ≤ pre f (pre j U) := by
  intro z hz
  change j (f z) ∈ U
  rw [t]
  exact hz

def Agree : Prop :=
  ∀ (U : Opens Y) (s : Coeff B.R U),
    ρ S (subopen t U) (pull u.σ (pre j U) (pull g.ringMap U s)) =
      pull u.σ (pre k U) (pull h.ringMap U s)

theorem iterate (z : Z) (U : Opens Y) (s : Coeff B.R U) (e : j (f z) ∈ U) :
    pullAt u z (onStalk g (f z) (germ B.R e s)) =
      germ S (show z ∈ pre f (pre j U) from e) (pull u.σ (pre j U) (pull g.ringMap U s)) :=
  (congrArg (pullAt u z) (onStalk_germ g e s)).trans
    (pullAt_germ u z (show f z ∈ pre j U from e) _)

theorem agreement_of_kernel (w : ∀ z : Z, equations g h (f z) ≤ RingHom.ker (pullAt u z)) :
    Agree g h u t := by
  intro U s
  apply GermFamily.germ_ext
  intro z
  have e : k (f z) ∈ U := z.property
  have d : j (f z) ∈ U := subopen t U z.property
  refine (StalkRing.restrict S (subopen t U) z.property _).trans ?_
  refine (iterate g u z U s d).symm.trans (Eq.trans ?_ (iterate h u z U s e))
  exact (to_ker g h (t z) _).mp (w z) _ _ _ (from_section d s) (from_section e s)

theorem kernel_of_agreement (w : Agree g h u t) (z : Z) :
    equations g h (f z) ≤ RingHom.ker (pullAt u z) := by
  apply (to_ker g h (t z) _).mpr
  rintro F _ s ⟨U,d,a,rfl,e⟩ hs
  have l : k (f z) ∈ U := by rw [← t z]; exact d
  have hs' : Rep B (germ B.R l a) F := ⟨U,l,a,rfl,e⟩
  rw [hs.unique hs']
  refine (iterate g u z U a d).trans (Eq.trans ?_ (iterate h u z U a l).symm)
  have hz : z ∈ pre f (pre k U) := l
  exact (StalkRing.restrict S (subopen t U) hz _).symm.trans
    (congrArg (germ S hz) (w U a))

theorem agreement_iff : Agree g h u t ↔
    ∀ z : Z, equations g h (f z) ≤ RingHom.ker (pullAt u z) :=
  ⟨kernel_of_agreement g h u t,agreement_of_kernel g h u t⟩
end Oka.Grauert.AnalyticEqualizer
