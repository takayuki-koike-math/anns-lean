module

public import Oka.ClosedQuotientFactorStalk

/-! A unique factorization through the quotient sheaf when the original stalk maps kill its defining ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction GermFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x : X}
variable (e : ∀ x : X, f x ∈ E)
variable {φ : ∀ x : X, stalk S (f x) →+* stalk R x}
variable (k : ∀ x, F (f x) ≤ RingHom.ker (φ x)) (h : OpenMembership F)

variable {σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R}

def Factors (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    (τ : sheaf D F E ⟶ ((Opens.map (into f e)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology E) (Opens.grothendieckTopology X)).obj R) : Prop :=
  ∀ (U : Opens Y) (s : Coeff S U), pull τ (Restriction.cut E U) (project D F E U s) = pull σ U s

def factor (r : Induces σ φ) : sheaf D F E ⟶ ((Opens.map (into f e)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology E) (Opens.grothendieckTopology X)).obj R :=
  morphism (can_factor D F e k h r.realizable)

theorem factors (r : Induces σ φ) : Factors D F e σ (factor D F e k h r) := by
  intro U s
  apply GermFamily.germ_ext
  intro z
  have t : f z.val ∈ U := z.property
  exact (pull_germ (can_factor D F e k h r.realizable)
    (show into f e z.val ∈ Restriction.cut E U from t) (project D F E U s)).trans
    ((factorAt_germ D F e k h t s).trans (r U s _ t).symm)

theorem unique {τ τ' : sheaf D F E ⟶ ((Opens.map (into f e)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology E) (Opens.grothendieckTopology X)).obj R}
    (a : Factors D F e σ τ) (b : Factors D F e σ τ') : τ = τ' := by
  apply GermFamily.ext
  intro P s
  apply GermFamily.germ_ext
  intro z
  let p := into f e z.val
  obtain ⟨U,hu,_,j,t,d⟩ := local_project D F s (show p ∈ P from z.property)
    (show p.val ∈ (⊤ : Opens Y) from trivial)
  have i := pre_le (into f e) j
  have w : z.val ∈ Transfer.pre (into f e) (Restriction.cut E U) := hu
  rw [← StalkRing.restrict R i w,← StalkRing.restrict R i w (pull τ' P s),
    pull_res τ j,pull_res τ' j,d,a U,b U]

include k h in
theorem existsUnique (r : Induces σ φ) :
    ∃! τ : sheaf D F E ⟶ ((Opens.map (into f e)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology E) (Opens.grothendieckTopology X)).obj R, Factors D F e σ τ :=
  ⟨factor D F e k h r,factors D F e k h r,fun _ a => unique D F e a (factors D F e k h r)⟩
end Oka.Grauert.ClosedQuotient
