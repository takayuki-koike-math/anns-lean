module

public import ANNSUedaBridge.FormalIVInterior
public import ANNSUedaBridge.FormalIVGerms

/-! # ANNS IV.2.14. Stalk formula over an arbitrary cofinal family -/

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

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

/-- A family of subsets supplying arbitrarily small neighbourhoods. Other
properties, such as being a Stein compactum, belong to the chosen predicate. -/
structure Basis (R : LocRingSpC) where
  good : Set R.space → Prop
  small : ∀ {x : R.space} {U : Opens R.space}, x ∈ U →
    ∃ K, good K ∧ x ∈ interior K ∧ K ⊆ (U : Set R.space)

namespace Basis

variable (P : Basis R)

structure Index (x : R.space) where
  carrier : Set R.space
  good : P.good carrier
  contains : x ∈ interior carrier

instance indexOrder : Preorder (P.Index x) :=
  Preorder.lift (fun i => OrderDual.toDual i.carrier)

theorem index_le (i j : P.Index x) : i ≤ j ↔ j.carrier ⊆ i.carrier := Iff.rfl

theorem refine_open (hx : x ∈ U) : ∃ i : P.Index x, i.carrier ⊆ (U : Set R.space) := by
  obtain ⟨K,hK,hxK,h⟩ := P.small hx
  exact ⟨⟨K,hK,hxK⟩,h⟩

instance indexNonempty : Nonempty (P.Index x) := by
  obtain ⟨i,_⟩ := P.refine_open (U := ⊤) (show x ∈ (⊤ : Opens R.space) from trivial)
  exact ⟨i⟩

instance indexDirected : IsDirectedOrder (P.Index x) := by
  constructor
  intro i j
  obtain ⟨k,hk⟩ := P.refine_open (U := insideOpen i.carrier ⊓ insideOpen j.carrier)
    (x := x) ⟨i.contains,j.contains⟩
  refine ⟨k,(P.index_le i k).mpr ?_,(P.index_le j k).mpr ?_⟩
  · exact fun _ hz => interior_subset (hk hz).1
  · exact fun _ hz => interior_subset (hk hz).2

abbrev Rings (x : R.space) (i : P.Index x) := B R i.carrier

def diagram (x : R.space) : Neighborhoods (P.Rings x) where
  cut := fun {i j} h => Compact.cut ((P.index_le i j).mp h)
  same _ _ := rfl
  comp _ _ _ := rfl

/-- Vanishing of a single germ gives one open set for the entire compatible family. -/
theorem vanish_near (h : IsFormal R) (hx : x ∈ interior K) (s : B R K)
    (hz : atPoint h hx s = 0) :
    ∃ (W : Opens R.space) (_ : x ∈ W) (i : (W : Set R.space) ⊆ K),
      ∀ (L : Set R.space) (j : L ⊆ (W : Set R.space)), cut (j.trans i) s = 0 := by
  let V := insideOpen K
  let a := toOpen h (U := V) (K := K) interior_subset s
  have he : germAt R (U := V) hx a = germAt R (U := V) hx 0 :=
    hz.trans (map_zero _).symm
  obtain ⟨W,hw,i,j,e⟩ := R.space.presheaf.germ_eq x (U := V) (V := V) hx hx a 0 he
  have ha : R.space.presheaf.map (homOfLE i.le).op a = 0 :=
    e.trans (map_zero (R.space.presheaf.map j.op).hom)
  let W' : Opens R.space := W
  let ii : W' ≤ V := i.le
  let inc : (W' : Set R.space) ⊆ K := Set.Subset.trans ii interior_subset
  have hb : toOpen h inc s = 0 := (open_smaller h (U := V) interior_subset ii s).symm.trans ha
  refine ⟨W',hw,inc,fun L l => ?_⟩
  rw [← toCompact_toOpen h inc l s,hb,map_zero]

def germs (h : IsFormal R) (x : R.space) :
    (P.diagram x).Germs (LocalRing R x) where
  atPoint i := atPoint h i.contains
  agree := fun {i j} g s => atPoint_cut h j.contains ((P.index_le i j).mp g) s
  cover := by
    intro z
    obtain ⟨U,hx,s,rfl⟩ := R.space.presheaf.exists_germ_eq z
    obtain ⟨i,hi⟩ := P.refine_open hx
    exact ⟨i,toCompact hi s,atPoint_open h i.contains hi s⟩
  vanish := by
    intro i s hz
    obtain ⟨W,hw,inc,e⟩ := vanish_near h i.contains s hz
    obtain ⟨j,hj⟩ := P.refine_open hw
    exact ⟨j,(P.index_le i j).mpr (hj.trans inc),e j.carrier hj⟩

/-- IV.2.14, stalk formula. This part works for any basis of neighbourhoods. -/
def stalkEquiv (h : IsFormal R) (x : R.space) :
    Ring.DirectLimit (P.Rings x) (P.diagram x).maps ≃+* LocalRing R x :=
  (P.germs h x).equiv

theorem stalkEquiv_of (h : IsFormal R) (i : P.Index x) (s : B R i.carrier) :
    P.stalkEquiv h x (Ring.DirectLimit.of (P.Rings x) (P.diagram x).maps i s) =
    atPoint h i.contains s := (P.germs h x).equiv_of i s

end Basis
end Compact

end ANNS.ChapterIV.SteinLimit
