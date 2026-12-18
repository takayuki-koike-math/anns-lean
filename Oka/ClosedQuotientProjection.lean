module

public import Oka.ClosedQuotientReduction
public import Oka.RestrictionKernel

/-! The canonical morphism from the ambient sheaf to the direct image of quotient functions and its local surjectivity. -/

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

abbrev project (E : Set Y) (U : Opens Y) :
    Coeff S U →+* Coeff (sheaf D F E) (Restriction.cut E U) :=
  fromAmbient D F (fun x : Restriction.cut E U => x.property)

theorem eval_project (a : Coeff S U) (x : Restriction.cut E U) :
    eval D F x (project D F E U a) =
      value D F (show x.val.val ∈ U from x.property) a := rfl

theorem project_res (E : Set Y) (i : V ≤ U) (a : Coeff S U) :
    project D F E V (ρ S i a) = ρ (sheaf D F E) (cut_le E i) (project D F E U a) :=
  ambient_cut D F (fun x : Restriction.cut E V => x.property) i a

def projection (E : Set Y) :
    S ⟶ ((Opens.map (Restriction.inclusion E)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology E)).obj (sheaf D F E) where
  hom := {
    app U := RingCat.ofHom (project D F E U.unop)
    naturality := by
      intro U V i
      apply RingCat.hom_ext
      ext a
      exact project_res D F E i.unop.le a }

theorem local_project (a : Coeff (sheaf D F E) P) (hp : p ∈ P) (hu : p.val ∈ U) :
    ∃ (V : Opens Y) (_ : p.val ∈ V) (_ : V ≤ U) (j : Restriction.cut E V ≤ P) (s : Coeff S V),
      ρ (sheaf D F E) j a = project D F E V s := by
  obtain ⟨Q,hq,t,W,i,v,e⟩ := local_ambient D F a hp
  obtain ⟨Z,rfl⟩ := ambient Q
  let V := Z ⊓ W ⊓ U
  have m : V ≤ Z := inf_le_left.trans inf_le_left
  have k : V ≤ W := inf_le_left.trans inf_le_right
  have j := cut_le E m
  refine ⟨V,⟨⟨hq,i ⟨p,hq⟩⟩,hu⟩,inf_le_right,j.trans t,ρ S k v,?_⟩
  rw [← Transfer.rr j t,e,project_res]
  rfl

theorem project_zero (a : Coeff S U) :
    project D F E U a = 0 ↔
      ∀ (y : Y) (hy : y ∈ U), y ∈ E → germ S hy a ∈ F y := by
  rw [project,ambient_zero]
  exact ⟨fun h y hy e => h ⟨⟨y,e⟩,hy⟩,fun h x => h _ x.property x.val.property⟩

theorem reduction_project (l : ∀ p : E, F p.val ≤ maximal D p.val) (a : Coeff S U) :
    ringPart (reduction D F l) (Restriction.cut E U) (project D F E U a) = scalar D E U a :=
  (B.induced E).ext fun x => reduce_ambient D F l (fun x : Restriction.cut E U => x.property) x a

theorem reduce_onto (l : ∀ p : E, F p.val ≤ maximal D p.val)
    (a : Coeff (B.induced E).R P) (hp : p ∈ P) :
    ∃ (Q : Opens E) (i : Q ≤ P), p ∈ Q ∧ ∃ b,
      ringPart (reduction D F l) Q b = ρ (B.induced E).R i a := by
  obtain ⟨U,_,s,Q,i,j,hq,e⟩ := lift_scalar D a hp
  refine ⟨Q,i,hq,ρ (sheaf D F E) j (project D F E U s),?_⟩
  rw [e,← reduction_project D F l]
  rfl
end Oka.Grauert.ClosedQuotient
