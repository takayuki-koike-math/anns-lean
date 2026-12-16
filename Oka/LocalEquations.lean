module

public import Oka.StalkPrimary

/-! Local equations presenting an arbitrary ideal of the base stalk, and point-supported presentations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable {D : Thickening S B}
open Stein.Open StalkRing StalkModule Adic
open Locality


structure Equations (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (p : Y) (I : Ideal (stalk S p)) where
  U : Opens Y
  mem : p ∈ U
  list : List (Coeff (Open.ring U S) ⊤)
  span : Locality.generated (S := S) (⟨p,mem⟩ : U) list = I

variable {I : Ideal (stalk S p)} (P : Equations S p I)

abbrev Equations.x : P.U := ⟨p,P.mem⟩
abbrev Equations.ideal := germIdeal P.x P.list
def Equations.closedAt (D : Thickening S B) : Prop := Only (openThick D P.U) P.list P.x

theorem Equations.eq :
    Ideal.map (StalkRing.fromOpen S P.U P.x) P.ideal = I := P.span

theorem Equations.vanishes_iff (D : Thickening S B) :
    Vanishes (openThick D P.U) P.list P.x ↔ I ≤ maximal D p :=
  (generated_maximal D P.x P.list).symm.trans (by rw [P.span])

theorem Equations.is_maximal (P : Equations S p (maximal D p)) :
    P.ideal = maximal (openThick D P.U) P.x := by
  let e := StalkRing.fromOpen S P.U P.x
  have eq : Ideal.map e P.ideal = Ideal.map e (maximal (openThick D P.U) P.x) :=
    P.eq.trans (maximal_open D P.U P.x).symm
  ext a
  have iff (J : Ideal (stalk (Open.ring P.U S) P.x)) :
      e a ∈ Ideal.map e J ↔ a ∈ J := by
    rw [Ideal.mem_map_iff_of_surjective e e.surjective]
    exact ⟨by rintro ⟨b,hb,h⟩; rwa [← e.injective h],fun h => ⟨_,h,rfl⟩⟩
  rw [← iff,← iff,eq]

variable (D) (b : Atlas B) (p : Y) (I : Ideal (stalk S p))

include b D in
theorem exists_near (hp : p ∈ W) : ∃ P : Equations S p I, P.U ≤ W := by
  obtain ⟨U,i,h,t⟩ := generate_ideal D b I hp
  obtain ⟨l,hl⟩ := t U le_rfl h
  exact ⟨⟨U,h,l,hl⟩,i⟩

include b in
theorem closed_near (hi : AtPoint D p I) (hp : p ∈ W) :
    ∃ P : Equations S p I, P.U ≤ W ∧ P.closedAt D := by
  obtain ⟨U,i,h,t⟩ := generate_primary D b I hi hp
  obtain ⟨l,hl,hc⟩ := t U le_rfl h
  exact ⟨⟨U,h,l,hl⟩,i,hc⟩

def equations := (exists_near D b p I (show p ∈ (⊤ : Opens Y) from trivial)).choose

def primary (hi : AtPoint D p I) :=
  (closed_near D b p I hi (show p ∈ (⊤ : Opens Y) from trivial)).choose

theorem primary_closed (hi : AtPoint D p I) : (primary D b p I hi).closedAt D :=
  (closed_near D b p I hi (show p ∈ (⊤ : Opens Y) from trivial)).choose_spec.2

abbrev coordinates := primary D b p (maximal D p) (maximal_atPoint D p)
theorem coordinates_closed : (coordinates D b p).closedAt D :=
  primary_closed D b p _ _

end Oka.Grauert.LocalAdic
