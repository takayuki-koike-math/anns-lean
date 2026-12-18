module

public import Oka.LocalDimensionRestriction
public import Oka.FibreDimensionLocalRealization

/-! The pointwise dimension estimate for a jumping locus, and its transport across the two open restrictions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}

/-- At the given point the dimension of the jump plus the degree is attained
as a lower bound on the dimension at some point of the original fibre. -/
def Estimate (A : Functions X) (B : Functions Y) (f : TopCat.of X ⟶ TopCat.of Y)
    (E : Set X) (q : ℕ) (y : Y) : Prop :=
  y ∈ jump A f E q → ∃ x ∈ stratum A f E q, f x = y ∧
    localDim B (jump A f E q) y + q ≤ localDim A E x

theorem estimate_source (i : E ⊆ U)
    (l : Estimate (onOpen A U) B (inclusion U ≫ f) (Subtype.val ⁻¹' E) q y) :
    Estimate A B f E q y := by
  rw [Estimate,jump_source A f i,stratum_source] at l
  intro hy
  obtain ⟨x,hx,e,v⟩ := l hy
  exact ⟨x.val,hx,e,v.trans (localDim_restrict A E x).le⟩

theorem estimate_target {z : V}
    (l : Estimate (onOpen A (pre f V)) (onOpen B V) (part f V) (Subtype.val ⁻¹' E) q z) :
    Estimate A B f E q z.val := by
  rw [Estimate,jump_target,stratum_target,localDim_restrict] at l
  intro hy
  obtain ⟨x,hx,e,r⟩ := l hy
  exact ⟨x.val,hx,congrArg Subtype.val e,r.trans (localDim_restrict A E x).le⟩

theorem estimate_small [T2Space X] [SecondCountableTopology X]
    [T2Space Y] [SecondCountableTopology Y] (a : Atlas A) (b : Atlas B)
    (g : Map A B f) (e : AnalyticSubset A E)
    (h : IsProperMap (fun x : E => f x.val)) (q : ℕ) (y : Y) :
    Estimate A B f E q y := by
  let _ := a.locallyCompact
  let _ := b.locallyCompact
  exact AnalyticSpace.FibreDimension.local_jump_realized
    (f := AnalyticSpace.ofMap a b g) (E := E) (q := q) (y := y) e h
end Oka.Grauert.LocalDimension
