module

public import Oka.ClosedQuotientInto
public import Oka.ClosedQuotientInclusion

/-! Factorization of a holomorphic map of thickenings through a closed subspace by vanishing of its defining ideal, with uniqueness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily Restriction RegularSequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x : X}
variable (e : ∀ x : X, f x ∈ E)
variable {A : Functions X} {g : Grauert.Map A B f} {T : Thickening R A}
variable (u : Layers.Lift T D g)
variable (b : Atlas B) (h : IdealFamily.Local F) (w : ∀ x : X, f x ∈ IdealFamily.zeros F)
variable (k : ∀ x : X, F (f x) ≤ RingHom.ker (RegularSequence.pullAt u x))

theorem induced : GermFamily.Induces u.σ (pullAt u) :=
  fun _ s x hx => (pullAt_germ u x hx s).symm

include k in
theorem lands (x : X) : f x ∈ zeros F := by
  intro t
  have one : (1 : stalk S (f x)) ∈ F (f x) := by rw [t]; trivial
  have a : pullAt u x 1 = 0 := k x one
  have := StalkRing.nontrivial T x
  rw [map_one] at a
  exact one_ne_zero a

def descend : Layers.Lift T (thick D F b h) (intoMap w g) where
  σ := factor D F w k (membership F h) (induced D u)
  square _ s := square_of_factor D F w u (lower D F b)
    (factors D F w k (membership F h) (induced D u)) s

theorem descend_project :
    Factors D F w u.σ (descend D F u b h w k).σ :=
  factors D F w k (membership F h) (induced D u)

theorem descend_germ (x : X) (s : stalk S (f x)) :
    pullAt (descend D F u b h w k) x (pullAt (inclusionLift D F b h) (into f w x) s) =
      pullAt u x s := by
  obtain ⟨U,_,hu,t,rfl⟩ := StalkRing.repr s (show f x ∈ (⊤ : Opens Y) from trivial)
  refine (congrArg (pullAt (descend D F u b h w k) x)
    (stalkMap_germ D F (p := into f w x) hu t)).trans ?_
  refine (pullAt_germ (descend D F u b h w k) x
    (show into f w x ∈ Restriction.cut (zeros F) U from hu)
    (project D F (zeros F) U t)).trans ?_
  exact (congrArg (germ R (show x ∈ Transfer.pre f U from hu))
    (descend_project D F u b h w k U t)).trans (pullAt_germ u x hu t).symm

theorem lift_iff :
    (∃! v : Layers.Lift T (thick D F b h) (intoMap w g), Factors D F w u.σ v.σ) ↔
      ∀ x, F (f x) ≤ RingHom.ker (pullAt u x) := by
  constructor
  · rintro ⟨v,t,_⟩
    exact kills_of_factor D F w (membership F h) (induced D u) t
  intro t
  refine ⟨descend D F u b h w t,descend_project D F u b h w t,fun v e => ?_⟩
  have a := ClosedQuotient.unique D F w e (descend_project D F u b h w t)
  cases v
  unfold descend at *
  simp only [Layers.Lift.mk.injEq]
  exact a
end Oka.Grauert.ClosedQuotient
