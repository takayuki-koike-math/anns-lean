module

public import Oka.AnalyticSpaceRepresentRelation
public import Mathlib.Topology.Sheaves.LocalPredicate

/-! A local predicate on chart germs specifies sections compatible under all changes of chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem.Cover
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}
variable (c : Cover F) {P Q : Opens (Points F)} {i j : Y}

structure Slot (p : Points F) where
  i : Y
  x : (c.chart i).source
  over : (c.chart i).base x = p

abbrev Values (p : Points F) :=
  ∀ a : Slot c p, (c.chart a.i).source.LocalRing a.x

def component {c : Cover F} (s : ∀ p : P, Values c p.val) (i : Y) (x : (c.chart i).area P) :
    (c.chart i).source.LocalRing x.val := s ⟨_,x.property⟩ ⟨i,x.val,rfl⟩

def Regular {c : Cover F} (s : ∀ p : P, Values c p.val) : Prop :=
  (∀ i : Y, ∃ a : Coeff (c.chart i).source.R ((c.chart i).area P),
    ∀ x : (c.chart i).area P, germ (c.chart i).source.R x.property a = component s i x) ∧
  ∀ (i j : Y) {T : AnalyticSpace} (f : T ⟶ (c.chart i).source) (g : T ⟶ (c.chart j).source),
    Related f g → ∀ (t : T) (u : f.base t ∈ (c.chart i).area P) (v : g.base t ∈ (c.chart j).area P),
      f.stalkMap t (component s i ⟨_,u⟩) = g.stalkMap t (component s j ⟨_,v⟩)

def predicate :
    TopCat.LocalPredicate (X := TopCat.of (Points F)) (Values c) where
  pred := Regular (c := c)
  res := by
    intro P Q l s h
    constructor
    · intro i
      obtain ⟨a,e⟩ := h.1 i
      refine ⟨ρ _ (pre_le (c.chart i).base l.le) a,fun x => ?_⟩
      rw [StalkRing.restrict]
      exact e ⟨_,l.le x.property⟩
    exact fun i j _ f g k t u v => h.2 i j f g k t (l.le u) (l.le v)
  locality := by
    intro P s h
    constructor
    · intro i
      apply ExistsUnique.exists
      apply GermFamily.glue (R := (c.chart i).source.R) (P := (c.chart i).area P)
        (v := component s i)
      intro x
      obtain ⟨Q,hq,l,k⟩ := h ⟨(c.chart i).base x.val,x.property⟩
      obtain ⟨a,e⟩ := k.1 i
      exact ⟨_,pre_le (c.chart i).base l.le,hq,a,e⟩
    intro i j T f g k t u v
    obtain ⟨Q,hq,l,a⟩ := h ⟨(c.chart i).base (f.base t),u⟩
    have hv : (c.chart j).base (g.base t) ∈ Q := (k.point t) ▸ hq
    exact a.2 i j f g k t hq hv
end Problem.Cover
end Oka.Grauert.AnalyticSpace
