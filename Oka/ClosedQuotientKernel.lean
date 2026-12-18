module

public import Oka.ClosedQuotientProjectionStalk

/-! The reduction kernel consists locally of images of ambient functions vanishing along the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (l : ∀ p : E, F p.val ≤ maximal D p.val)

theorem reduction_res (j : Q ≤ P) (a : Coeff (sheaf D F E) P) :
    ringPart (reduction D F l) Q (ρ (sheaf D F E) j a) =
      ρ (B.induced E).R j (ringPart (reduction D F l) P a) := rfl

theorem project_vanishes (a : Coeff S U) :
    ringPart (reduction D F l) (Restriction.cut E U) (project D F E U a) = 0 ↔
      B.vanishes E (D.map U a) := by
  rw [reduction_project]
  constructor
  · intro h x hx
    let z : Restriction.cut E U := ⟨⟨x.val,hx⟩,x.property⟩
    have t := congrArg ((B.induced E).ev z) h
    rw [scalar_eval,map_zero] at t
    exact t
  intro h
  apply (B.induced E).ext
  intro x
  rw [scalar_eval,map_zero]
  exact h ⟨x.val.val,x.property⟩ x.val.property

theorem lift_kernel (a : Coeff (sheaf D F E) P) (hp : p ∈ P) (hu : p.val ∈ U)
    (ha : ringPart (reduction D F l) P a = 0) :
    ∃ (V : Opens Y) (_ : p.val ∈ V) (_ : V ≤ U) (j : Restriction.cut E V ≤ P) (s : Coeff S V),
      ρ (sheaf D F E) j a = project D F E V s ∧ B.vanishes E (D.map V s) := by
  obtain ⟨V,hv,i,j,s,e⟩ := local_project D F a hp hu
  refine ⟨V,hv,i,j,s,e,(project_vanishes D F l s).mp ?_⟩
  rw [← e,reduction_res,ha,map_zero]

theorem eval_kernel (a : Coeff (sheaf D F E) P) (x : P)
    (ha : ringPart (reduction D F l) P a = 0) :
    ∃ t ∈ Components.along D E x.val.val, mk D F x.val.val t = eval D F x a := by
  obtain ⟨V,hv,_,j,s,e,k⟩ := lift_kernel D F l a x.property
    (show x.val.val ∈ (⊤ : Opens Y) from trivial) ha
  refine ⟨germ S hv s,⟨V,hv,s,k,rfl⟩,?_⟩
  have h := congrArg (eval D F (⟨x.val,hv⟩ : Restriction.cut E V)) e
  exact h.symm

theorem project_vanishes_iff (a : Coeff S U) :
    ringPart (reduction D F l) (Restriction.cut E U) (project D F E U a) = 0 ↔
      ∀ (y : Y) (hy : y ∈ U), germ S hy a ∈ Components.along D E y := by
  rw [project_vanishes]
  exact ⟨fun k _ hy => ⟨U,hy,a,k,rfl⟩,fun k x hx =>
    ((Components.along_iff D x.property a).mp (k x.val x.property)).self_of_nhds x.property hx⟩
end Oka.Grauert.ClosedQuotient
