module

public import Oka.StalkPointCoordinates

/-! Representing an ideal supported at the closed point by equations with no other common zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)
open Stein.Open StalkRing StalkModule Adic


def AtPoint (p : Y) (I : Ideal (stalk S p)) : Prop :=
  ∀ z ∈ maximal D p, ∃ n : ℕ, z^n ∈ I

theorem maximal_atPoint (p : Y) : AtPoint D p (maximal D p) :=
  fun z hz => ⟨1,by rwa [pow_one]⟩

theorem generated_mem (x : U) (l : List (Coeff (Open.ring U S) ⊤))
    (z : Coeff (Open.ring U S) ⊤) (hz : z ∈ l) :
    StalkRing.fromOpen S U x (StalkRing.global (Open.ring U S) x z) ∈ generated (S := S) x l :=
  (generated_le x l _).mp le_rfl z hz

theorem generated_maximal (x : U) (l : List (Coeff (Open.ring U S) ⊤)) :
    generated (S := S) x l ≤ maximal D x.val ↔ Vanishes (openThick D U) l x := by
  simp only [generated_le,mem_maximal,open_eval,eval_global,Vanishes]

theorem primary_append (x : U) (l r : List (Coeff (Open.ring U S) ⊤))
    (hr : Only (openThick D U) r x) (hv : Vanishes (openThick D U) r x)
    (hi : AtPoint D x.val (generated (S := S) x l)) :
    ∃ m : List (Coeff (Open.ring U S) ⊤),
      generated (S := S) x m = generated (S := S) x l ∧ Only (openThick D U) m x := by
  have h : generated (S := S) x r ≤ maximal D x.val := (generated_maximal D x r).mpr hv
  choose! n hn using fun z hz => hi _ (h (generated_mem x r z hz))
  let t := fun z => z ^ n z
  let m := l ++ r.map t
  refine ⟨m,le_antisymm ((generated_le x m _).mpr ?_) ((generated_le x l _).mpr ?_),?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact generated_mem x l z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    simp only [t,map_pow]
    exact hn a ha
  · intro z hz
    exact generated_mem x m z (List.mem_append_left _ hz)
  · intro y hy
    apply hr
    intro z hz
    have e := hy (t z) (List.mem_append_right _ (List.mem_map_of_mem hz))
    rw [← eval_global,show t z = z ^ n z from rfl,map_pow,map_pow,eval_global] at e
    exact eq_zero_of_pow_eq_zero e

theorem generate_primary (b : Atlas B) (I : Ideal (stalk S p))
    (hi : AtPoint D p I) (hp : p ∈ W) :
    ∃ (U : Opens Y) (_ : U ≤ W) (_ : p ∈ U), ∀ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V),
      ∃ l : List (Coeff (Open.ring V S) ⊤),
        generated (S := S) (⟨p,hv⟩ : V) l = I ∧ Only (openThick D V) l (⟨p,hv⟩ : V) := by
  obtain ⟨P,i,hP,f⟩ := generate_ideal D b I hp
  obtain ⟨U,j,h,g⟩ := isolate D b hP
  refine ⟨U,j.trans i,h,?_⟩
  intro V k hv
  obtain ⟨l,hl⟩ := f V (k.trans j) hv
  obtain ⟨r,hr,hv'⟩ := g V k hv
  obtain ⟨m,hm,ho⟩ := primary_append D ⟨p,hv⟩ l r hr hv' (hl.symm ▸ hi)
  exact ⟨m,hm.trans hl,ho⟩

end Oka.Grauert.Locality
