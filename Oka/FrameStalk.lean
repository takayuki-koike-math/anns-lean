module

public import Oka.FramePair
public import Oka.FormalComparisonStalk

/-! Stalk cochains of a tower, with the full action of the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}

def cochains (C : Tower S) (p : Y) :
    let _ := StalkRing.ring D p
    Cochains (stalk S p) := by
  let _ := StalkRing.ring D p
  let _ (i : ℕ) := structureAt c (C.X i) p
  refine {
    X := fun i => G c (C.X i) p
    ab := fun _ => inferInstance
    modu := fun i => structureAt c (C.X i) p
    d := fun i => FormalComparison.linear c p (C.d i)
    start := ?_
    sq := fun i x => zero_morph c (C.sq i) x }
  apply LinearMap.ext
  intro x
  change morph c p (C.d 0) x = 0
  obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,C.start]
  exact at_zero c h

theorem left_eq (C : Tower S) (p : Y) (j : ℕ) (x : G c (C.X (j-1)) p) :
    let _ := StalkRing.ring D p
    (cochains D c C p).left j x = morph c p (C.before j) x := by
  let _ := StalkRing.ring D p
  cases j with
  | zero =>
    obtain ⟨U,_,h,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [morph_germ]
    rfl
  | succ i => rfl

theorem Bounded.at_stalk {C : Tower S} (h : Bounded C n) (p : Y) (j : ℕ) (hj : n ≤ j) :
    let _ := StalkRing.ring D p
    Subsingleton ((cochains D c C p).X j) := by
  let _ := StalkRing.ring D p
  have eq (x : G c (C.X j) p) : x = 0 := by
    obtain ⟨U,_,hu,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [(h j hj U).elim s 0,at_zero]
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

def block {C : Tower S} (P : Columns (C.X n) U J) (hp : p ∈ U) :
    let _ := StalkRing.ring D p
    Block (cochains D c C p) n P.I J :=
  let _ := StalkRing.ring D p
  { finite := inferInstance
    lift := LocalRank.combine c P.s hp
    out := matrix D P.m hp }
end Oka.Grauert.Perfect
