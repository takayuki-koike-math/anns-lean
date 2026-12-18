module

public import Oka.AnalyticSpaceRepresentTransfer
public import Oka.AnalyticSpaceRepresentPull

/-! Giving a section is equivalent to giving matching sections on all charts. -/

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
variable {c : Cover F} {P Q : Opens (Points F)} {i j : Y}

abbrev Pieces (c : Cover F) (P : Opens (Points F)) :=
  ∀ i : Y, Coeff (c.chart i).source.R ((c.chart i).area P)

def Match (s : Pieces c P) : Prop :=
  ∀ (i j : Y) {T : AnalyticSpace} (f : T ⟶ (c.chart i).source) (g : T ⟶ (c.chart j).source),
    Related f g → ∀ (t : T) (u : f.base t ∈ (c.chart i).area P) (v : g.base t ∈ (c.chart j).area P),
      f.stalkMap t (germ (c.chart i).source.R u (s i)) =
        g.stalkMap t (germ (c.chart j).source.R v (s j))

def pieces (s : Coeff (sheaf c) P) : Pieces c P := fun i => view c i P s

theorem pieces_match (s : Coeff (sheaf c) P) : Match (pieces s) := by
  intro i j T f g h t u v
  have e : Regular (show sections c P from s).val := (show sections c P from s).property
  exact (congrArg (f.stalkMap t) (view_germ c i s ⟨_,u⟩)).trans
    ((e.2 i j f g h t u v).trans (congrArg (g.stalkMap t) (view_germ c j s ⟨_,v⟩)).symm)

theorem ext_views {s t : Coeff (sheaf c) P}
    (h : ∀ i, view c i P s = view c i P t) : s = t := by
  apply ext
  intro i x
  rw [← view_germ,← view_germ,h i]

def values (s : Pieces c P) (p : P) : Values c p.val :=
  fun a => germ (c.chart a.i).source.R
    (show a.x ∈ (c.chart a.i).area P from
      (show (c.chart a.i).base a.x ∈ P from a.over.symm ▸ p.property)) (s a.i)

theorem regular_values {s : Pieces c P} (h : Match s) : Regular (values s) :=
  ⟨fun i => ⟨s i,fun _ => rfl⟩,h⟩

def assemble {s : Pieces c P} (h : Match s) : Coeff (sheaf c) P :=
  show sections c P from ⟨values s,regular_values h⟩

theorem assemble_view {s : Pieces c P} (h : Match s) (i : Y) :
    view c i P (assemble h) = s i :=
  GermFamily.germ_ext fun x => view_germ c i (assemble h) x

theorem view_injective (l : P ≤ (c.chart i).image) :
    Function.Injective (view c i P) := by
  intro s t e
  apply ext_views
  intro j
  obtain ⟨k,r⟩ := transition (c.chart j) l
  apply GermFamily.germ_ext
  intro x
  have hx : k.base x ∈ (c.chart i).area P := by
    change (c.chart i).base (k.base x) ∈ P
    rw [← r.point]
    exact x.property
  apply ((OpenPart.immersion ((c.chart j).area P)).stalk x).injective
  exact (pieces_match s j i _ k r x x.property hx).trans
    ((congrArg (fun a => k.stalkMap x (germ (c.chart i).source.R hx a)) e).trans
      (pieces_match t j i _ k r x x.property hx).symm)
end Problem.Cover
end Oka.Grauert.AnalyticSpace
