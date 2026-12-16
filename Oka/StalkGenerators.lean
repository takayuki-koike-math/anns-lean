module

public import Oka.StalkTransport
public import Oka.ReductionCoherence

/-! Any ideal in an analytic local ring has a finite list of representatives on every sufficiently small neighbourhood. -/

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


theorem represent_family {K : Type} [Fintype K] (s : K → stalk S p) (hp : p ∈ W) :
    ∃ (U : Opens Y) (_ : U ≤ W) (h : p ∈ U) (a : K → Coeff S U),
      ∀ j, StalkRing.germ S h (a j) = s j := by
  choose V i hv a ha using fun k => StalkRing.repr (s k) hp
  obtain ⟨U,u,h,k⟩ := Thickening.refine_all hp hv
  exact ⟨U,u,h,fun j => ρ S (k j) (a j),fun j => (StalkRing.restrict S _ _ _).trans (ha j)⟩

abbrev generated (x : U) (l : List (Coeff (Open.ring U S) ⊤)) : Ideal (stalk S x.val) :=
  Ideal.map (StalkRing.fromOpen S U x) (germIdeal x l)

theorem generated_le (x : U) (l : List (Coeff (Open.ring U S) ⊤)) (I : Ideal (stalk S x.val)) :
    generated x l ≤ I ↔ ∀ z ∈ l, StalkRing.fromOpen S U x
      (StalkRing.global (Open.ring U S) x z) ∈ I := by
  rw [generated,Ideal.map_le_iff_le_comap,germIdeal_le]
  rfl

theorem generate_family {K : Type} [Fintype K] (s : K → stalk S p) (hp : p ∈ W) :
    ∃ (U : Opens Y) (_ : U ≤ W) (_ : p ∈ U), ∀ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V),
      ∃ l : List (Coeff (Open.ring V S) ⊤),
        generated (S := S) (⟨p,hv⟩ : V) l = Ideal.span (Set.range s) := by
  obtain ⟨U,i,h,a,ha⟩ := represent_family s hp
  refine ⟨U,i,h,?_⟩
  intro V j hv
  let x : V := ⟨p,hv⟩
  let t : K → Coeff (Open.ring V S) ⊤ := fun k => ρ S (up_le V) (ρ S j (a k))
  have eq (k : K) : StalkRing.fromOpen S V x
      (StalkRing.global (Open.ring V S) x (t k)) = s k :=
    (StalkRing.fromOpen_global S V x _).trans ((StalkRing.restrict S j hv _).trans (ha k))
  let l := Finset.univ.toList.map t
  refine ⟨l,le_antisymm ((generated_le x l _).mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · intro z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    rw [eq]
    exact Ideal.subset_span (Set.mem_range_self _)
  · rintro _ ⟨k,rfl⟩
    rw [← eq]
    exact (generated_le x l _).mp le_rfl _ (List.mem_map_of_mem (by simp))

include D in
theorem generate_ideal (b : Atlas B) (I : Ideal (stalk S p)) (hp : p ∈ W) :
    ∃ (U : Opens Y) (_ : U ≤ W) (_ : p ∈ U), ∀ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V),
      ∃ l : List (Coeff (Open.ring V S) ⊤), generated (S := S) (⟨p,hv⟩ : V) l = I := by
  obtain ⟨s,hs⟩ := (isNoetherianRing_iff_ideal_fg _).mp (noetherian D b p) I
  obtain ⟨U,i,h,t⟩ := generate_family (fun k : s => (k.val : stalk S p)) hp
  have e : Set.range (fun k : s => (k.val : stalk S p)) = (s : Set (stalk S p)) := by
    ext a
    exact ⟨by rintro ⟨k,rfl⟩; exact k.property,fun h => ⟨⟨a,h⟩,rfl⟩⟩
  rw [e,hs] at t
  exact ⟨U,i,h,t⟩

end Oka.Grauert.Locality
