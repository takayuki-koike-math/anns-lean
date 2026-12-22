module

public import ANNSUedaBridge.FormalIVRepresentatives
public import ANNSUedaBridge.FormalSpaceDefinition
public import ANNS.ChapterIII.GermZeroLocus
public import ANNS.ChapterIII.SpaceLocalRings

/-! # ANNS IV.2.14. Families of germs on a neighbourhood of a point -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

abbrev Family (R : LocRingSpC) := ∀ y : R.space, LocalRing R y
abbrev Ideals (R : LocRingSpC) := ∀ y : R.space, Ideal (LocalRing R y)

/-- A family only needs a common representative in a neighbourhood of x. -/
def Regular (a : Family R) (x : R.space) : Prop :=
  ∃ (V : Opens R.space), x ∈ V ∧ ∃ s : Ringed.Sections R.space V,
    ∀ y (hy : y ∈ V), a y = germAt R hy s

def ofSection (s : Ringed.Sections R.space U) : Family R :=
  fun y => if h : y ∈ U then germAt R h s else 0

theorem ofSection_apply (s : Ringed.Sections R.space U) (u : x ∈ U) :
    ofSection s x = germAt R u s := dite_eq_left u

theorem ofSection_regular (s : Ringed.Sections R.space U) (u : x ∈ U) :
    Regular (ofSection s) x :=
  ⟨U,u,s,fun _ v => ofSection_apply s v⟩

theorem realize (t : LocalRing R x) : ∃ f : Family R, Regular f x ∧ f x = t := by
  obtain ⟨U,u,s,rfl⟩ := R.space.presheaf.exists_germ_eq t
  exact ⟨ofSection s,ofSection_regular s u,ofSection_apply s u⟩

theorem on_tuple [Finite I] {a : I → Family R} (h : ∀ i, Regular (a i) x) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ s : I → Ringed.Sections R.space U,
      ∀ y (hy : y ∈ U) i, a i y = germAt R hy (s i) := by
  choose V v t e using h
  obtain ⟨U,u,l⟩ := Near.commonOpen (K := {x}) V
    (fun i => singleton_subset_iff.mpr (v i))
  refine ⟨U,u (mem_singleton x),fun i => R.space.presheaf.map (homOfLE (l i)).op (t i),?_⟩
  intro y hy i
  exact (e i y (l i hy)).trans (germAt_res (l i) hy (t i)).symm

variable {a b : Family R}

theorem Regular.eventually (h : Regular a x) : ∀ᶠ y in 𝓝 x, Regular a y := by
  obtain ⟨V,v,t,e⟩ := h
  exact (V.isOpen.eventually_mem v).mono fun _ u => ⟨V,u,t,e⟩

theorem Regular.near_eq (h : Regular a x) (g : Regular b x) (e : a x = b x) :
    ∀ᶠ y in 𝓝 x, a y = b y := by
  obtain ⟨V,v,t,l⟩ := h
  obtain ⟨U,u,s,r⟩ := g
  have d := Near.near_eq (s := t) (t := s) v u ((l _ v).symm.trans (e.trans (r _ u)))
  filter_upwards [V.isOpen.mem_nhds v,U.isOpen.mem_nhds u,d] with y vy uy eq
  exact (l _ vy).trans ((eq vy uy).trans (r _ uy).symm)

theorem regular_one (x : R.space) : Regular (1 : Family R) x :=
  ⟨⊤,trivial,1,fun _ v => (map_one (germAt R v)).symm⟩

theorem regular_zero (x : R.space) : Regular (0 : Family R) x :=
  ⟨⊤,trivial,0,fun _ v => (map_zero (germAt R v)).symm⟩

theorem Regular.add (h : Regular a x) (g : Regular b x) : Regular (a+b) x := by
  obtain ⟨V,v,t,l⟩ := h
  obtain ⟨U,u,s,r⟩ := g
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  refine ⟨U ⊓ V,⟨u,v⟩,R.space.presheaf.map (homOfLE j).op t +
    R.space.presheaf.map (homOfLE i).op s,fun y hy => ?_⟩
  rw [Pi.add_apply,l _ hy.2,r _ hy.1,map_add,germAt_res,germAt_res]

theorem Regular.mul (h : Regular a x) (g : Regular b x) : Regular (a*b) x := by
  obtain ⟨V,v,t,l⟩ := h
  obtain ⟨U,u,s,r⟩ := g
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  refine ⟨U ⊓ V,⟨u,v⟩,R.space.presheaf.map (homOfLE j).op t *
    R.space.presheaf.map (homOfLE i).op s,fun y hy => ?_⟩
  rw [Pi.mul_apply,l _ hy.2,r _ hy.1,map_mul,germAt_res,germAt_res]

theorem Regular.sub (h : Regular a x) (g : Regular b x) : Regular (a-b) x := by
  obtain ⟨V,v,t,l⟩ := h
  obtain ⟨U,u,s,r⟩ := g
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  refine ⟨U ⊓ V,⟨u,v⟩,R.space.presheaf.map (homOfLE j).op t -
    R.space.presheaf.map (homOfLE i).op s,fun y hy => ?_⟩
  rw [Pi.sub_apply,l _ hy.2,r _ hy.1,map_sub,germAt_res,germAt_res]

theorem regular_sum {a : I → Family R} (h : ∀ i, Regular (a i) x) (s : Finset I) :
    Regular (∑ i ∈ s, a i) x := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact regular_zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Frisch

end ANNS.ChapterIV.SteinLimit
