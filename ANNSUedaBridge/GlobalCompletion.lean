module

public import ANNSUedaBridge.GlobalRestriction

/-! # ANNS IV.3.2 and IV.3.7, degree zero. A global section of the completed sheaf is exactly a compatible family of finite sections -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
open JetSystem
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
namespace GlobalSections

open Line.GlobalJet
variable (C)

def level (n : ℕ) : Completion C →ₗ[ℂ] Thick C n where
  toFun x := ⟨fun p => x.val p n,x.property.1 n⟩
  map_add' _ _ := rfl
  map_smul' z x := by
    apply Line.GlobalJet.ext
    intro p
    rfl

theorem level_down (h : m ≤ n) (x : Completion C) :
    down C h (level C n x) = level C m x :=
  Line.GlobalJet.ext fun p => x.property.2 ⟨p,trivial⟩ m n h

theorem level_ext {x y : Completion C} (e : ∀ n, level C n x = level C n y) : x = y := by
  apply Subtype.ext
  funext p n
  exact congrArg (Line.GlobalJet.ev p.val n) (e n)

theorem level_onto (a : ∀ n,Thick C n)
    (h : ∀ m n (l : m ≤ n),down C l (a n) = a m) :
    ∃ x : Completion C,∀ n, level C n x = a n := by
  refine ⟨⟨fun p n => (a n).val p,fun n => (a n).property,?_⟩,fun _ => rfl⟩
  intro p m n l
  exact congrArg (Line.GlobalJet.ev p.val m) (h m n l)

def series : Along C →ₗ[ℂ] Completion C where
  toFun x := ⟨fun p => JetSystem.expand p.val (x.val p),regular_expand x.property⟩
  map_add' x y := Subtype.ext (funext fun p => map_add (JetSystem.expand p.val) _ _)
  map_smul' z x := by
    apply Subtype.ext
    funext p n
    exact map_mul (FormalCoefficient.quotient p.val n) (AnalyticGerm.constant p.val.val z) (x.val p)

theorem level_series (n : ℕ) (x : Along C) : level C n (series C x) = restrictJet C n x := rfl

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
