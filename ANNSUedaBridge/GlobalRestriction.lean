module

public import ANNSUedaBridge.GlobalCoefficients
public import ANNSUedaBridge.TaylorSection

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Actual restriction to finite thickenings and Taylor lifting of global functions -/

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

def restrictJet (n : ℕ) : Along C →ₗ[ℂ] Thick C n where
  toFun x := ⟨fun p => Logarithmic.projection n p.val (x.val p),projects n x.property⟩
  map_add' x y := Line.GlobalJet.ext fun p => map_add (Logarithmic.projection n p)
    (atPoint p x) (atPoint p y)
  map_smul' z x := Line.GlobalJet.ext fun p =>
    map_mul (FormalCoefficient.quotient p n) (AnalyticGerm.constant p.val z) (atPoint p x)

theorem restrictJet_ev (n : ℕ) (x : Along C) (p : C) :
    Line.GlobalJet.ev p n (restrictJet C n x) =
      Logarithmic.projection n p (atPoint p x) := rfl

theorem down_restrictJet (h : m ≤ n) (x : Along C) :
    down C h (restrictJet C n x) = restrictJet C m x := by
  apply Line.GlobalJet.ext
  intro p
  rfl

variable {C} {d : Dilation C} (s : d.Split)
def lift (s : d.Split) (n : ℕ) (x : Thick C n) : Along C :=
  ⟨fun p => s.taylor p.val n (x.val p),s.regular n x.property⟩

theorem restrict_lift (n : ℕ) (x : Thick C n) :
    restrictJet C n (lift s n x) = x := by
  apply Line.GlobalJet.ext
  intro p
  exact s.rightInverse p n (Line.GlobalJet.ev p n x)

include s in
theorem restrict_surjective (n : ℕ) : Surjective (restrictJet C n) :=
  fun y => ⟨_,restrict_lift s n y⟩

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
