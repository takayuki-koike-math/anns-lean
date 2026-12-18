module

public import Oka.FlatFamilyConstancy
public import Oka.JointGenericFreeness

/-! A dense open set with simultaneous trivializations and all point-supported comparisons, allowing singular base points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {g : Map A B f}
variable (u : Layers.Lift T (unthick B) g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (k : ∀ x, FlatOver u M d x)
include a b hf hM k

theorem generic :
    ∃ Z : Set Y, AnalyticSubset B Z ∧ Dense Zᶜ ∧
      ∀ p ∉ Z, ∃ (V : Opens Y) (_ : p ∈ V) (m : ℕ) (r : ℕ → ℕ),
        (∀ i ≥ m, r i = 0) ∧
        (∀ i, ImageRank.TrivialOn (Parameter.image u M i) V (r i)) ∧
        ∀ y ∈ V, ∀ i,
          h u M b.scalars b i y = r i ∧
          ∀ (I : Ideal (stalk B.R y)) (P : Equations B.R y I) (o : P.closedAt (unthick B))
            (n : ℕ), Function.Bijective (LocalAdic.change u M i b.scalars y P a o n) := by
  obtain ⟨Z,hZ,dZ,t⟩ := ImageRank.generic u M a b hf hM
  refine ⟨Z,hZ,dZ,fun p hp => ?_⟩
  obtain ⟨V,hv,m,r,e,w⟩ := t p hp
  refine ⟨V,hv,m,r,e,w,fun y hy i => ?_⟩
  have l (j) : LocalRank.FreeNear (Parameter.image u M j) y (r j) := ⟨V,hy,w j⟩
  have fl : FlatAlong u M y d := fun x _ => k x
  have v := (all_degrees u b.scalars d a b hf hM (Atlas.coherent b) y fl).mp
    (fun j => ⟨_,l j⟩) i
  exact ⟨(size_eq u b.scalars d a b hf hM (Atlas.coherent b) y fl i v).trans
      (LocalRank.size_of_near (unthick B) b.scalars _ y b rfl (l i)),
    (all_cuts u b.scalars d a b hf hM (Atlas.coherent b) y fl i).mp v⟩
end Oka.Grauert.FlatFamily
