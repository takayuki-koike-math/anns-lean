module

public import Oka.ClosedQuotientFactor

/-! The stalk criterion for factorization through a locally presented quotient of an ambient ring sheaf. -/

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

include h in
theorem kills_of_factor (r : Induces σ φ) {τ : sheaf D F E ⟶ ((Opens.map (into f e)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology E) (Opens.grothendieckTopology X)).obj R}
    (t : Factors D F e σ τ) (x : X) : F (f x) ≤ RingHom.ker (φ x) := by
  intro z hz
  obtain ⟨U,_,hu,s,rfl⟩ := StalkRing.repr z (show f x ∈ (⊤ : Opens Y) from trivial)
  let p := into f e x
  have hp : p ∈ Restriction.cut E U := hu
  have a : germ (sheaf D F E) hp (project D F E U s) = 0 := by
    rw [← stalkMap_germ D F (p := p) (show p.val ∈ U from hu),← RingHom.mem_ker,
      stalkMap_kernel D F h]
    exact hz
  obtain ⟨Q,hq,j,d⟩ := StalkRing.vanishes a
  have w : x ∈ Transfer.pre (into f e) Q := hq
  rw [RingHom.mem_ker,← r U s x hu]
  change germ R (show x ∈ Transfer.pre (into f e) (Restriction.cut E U) from hu) (pull σ U s) = 0
  rw [← t U s,← StalkRing.restrict R (pre_le (into f e) j) w,pull_res τ j,d,map_zero,map_zero]

include h in
theorem factor_iff (r : Induces σ φ) :
    (∃! τ : sheaf D F E ⟶ ((Opens.map (into f e)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology E) (Opens.grothendieckTopology X)).obj R, Factors D F e σ τ) ↔
      ∀ x, F (f x) ≤ RingHom.ker (φ x) := by
  refine ⟨?_,fun z => ClosedQuotient.existsUnique D F e z h r⟩
  rintro ⟨_,t,_⟩
  exact kills_of_factor D F e h r t
end Oka.Grauert.ClosedQuotient
