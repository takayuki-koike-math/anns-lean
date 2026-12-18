module

public import Oka.AnalyticSpacePatchRelation
public import Mathlib.Topology.Sheaves.LocalPredicate

/-! A sheaf condition on families of chart germs, tested by morphisms with the same two components. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

structure Slot (p : X × Z) where
  i : X × Z
  x : (chart i).source
  over : (chart i).base x = p

abbrev Values (p : X × Z) :=
  ∀ a : Slot p, (chart a.i).source.LocalRing a.x

def component (s : ∀ p : P, Values p.val) (i : X × Z) (x : (chart i).region P) :
    (chart i).source.LocalRing x.val := s ⟨_,x.property⟩ ⟨i,x.val,rfl⟩

def Regular (s : ∀ p : P, Values p.val) : Prop :=
  (∀ i : X × Z, ∃ a : Coeff (chart i).source.R ((chart i).region P),
    ∀ x : (chart i).region P, germ (chart i).source.R x.property a = component s i x) ∧
  ∀ (i j : X × Z) {T : AnalyticSpace} (f : T ⟶ (chart i).source) (g : T ⟶ (chart j).source),
    Related f g → ∀ (t : T) (u : f.base t ∈ (chart i).region P) (v : g.base t ∈ (chart j).region P),
      f.stalkMap t (component s i ⟨_,u⟩) = g.stalkMap t (component s j ⟨_,v⟩)

def predicate (X Z : AnalyticSpace) :
    TopCat.LocalPredicate (X := TopCat.of (X × Z)) Values where
  pred := Regular
  res := by
    intro P Q l s h
    constructor
    · intro i
      obtain ⟨a,e⟩ := h.1 i
      refine ⟨ρ _ (pre_le (chart i).base l.le) a,fun x => ?_⟩
      rw [StalkRing.restrict]
      exact e ⟨_,l.le x.property⟩
    exact fun i j _ f g k t u v => h.2 i j f g k t (l.le u) (l.le v)
  locality := by
    intro P s h
    constructor
    · intro i
      apply ExistsUnique.exists
      apply GermFamily.glue (R := (chart i).source.R) (P := (chart i).region P)
        (v := component s i)
      intro x
      obtain ⟨Q,hq,l,k⟩ := h ⟨(chart i).base x.val,x.property⟩
      obtain ⟨a,e⟩ := k.1 i
      exact ⟨_,pre_le (chart i).base l.le,hq,a,e⟩
    intro i j T f g k t u v
    obtain ⟨Q,hq,l,a⟩ := h ⟨(chart i).base (f.base t),u⟩
    have hv : (chart j).base (g.base t) ∈ Q := (k.point t) ▸ hq
    exact a.2 i j f g k t hq hv
end ProductPatch
end Oka.Grauert.AnalyticSpace
