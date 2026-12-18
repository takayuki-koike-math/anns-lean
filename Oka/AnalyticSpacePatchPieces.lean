module

public import Oka.AnalyticSpacePatchCompare
public import Oka.AnalyticSpacePatchPull

/-! Characterization of product sections by tuples of sections on the chart domains. -/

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

abbrev Pieces (P : Opens (X × Z)) :=
  ∀ i : X × Z, Coeff (chart i).source.R ((chart i).region P)

def Match (s : Pieces P) : Prop :=
  ∀ (i j : X × Z) {T : AnalyticSpace} (f : T ⟶ (chart i).source) (g : T ⟶ (chart j).source),
    Related f g → ∀ (t : T) (u : f.base t ∈ (chart i).region P) (v : g.base t ∈ (chart j).region P),
      f.stalkMap t (germ (chart i).source.R u (s i)) =
        g.stalkMap t (germ (chart j).source.R v (s j))

def pieces (s : Coeff (sheaf X Z) P) : Pieces P := fun i => view i P s

theorem pieces_match (s : Coeff (sheaf X Z) P) : Match (pieces s) := by
  intro i j T f g h t u v
  have e : Regular (show sections P from s).val := (show sections P from s).property
  exact (congrArg (f.stalkMap t) (view_germ i s ⟨_,u⟩)).trans
    ((e.2 i j f g h t u v).trans (congrArg (g.stalkMap t) (view_germ j s ⟨_,v⟩)).symm)

theorem ext_views {s t : Coeff (sheaf X Z) P}
    (h : ∀ i, view i P s = view i P t) : s = t := by
  apply ext
  intro i x
  rw [← view_germ,← view_germ,h i]

def values (s : Pieces P) (p : P) : Values p.val :=
  fun a => germ (chart a.i).source.R
    (show a.x ∈ (chart a.i).region P from
      (show (chart a.i).base a.x ∈ P from a.over.symm ▸ p.property)) (s a.i)

theorem regular_values {s : Pieces P} (h : Match s) : Regular (values s) :=
  ⟨fun i => ⟨s i,fun _ => rfl⟩,h⟩

def assemble {s : Pieces P} (h : Match s) : Coeff (sheaf X Z) P :=
  show sections P from ⟨values s,regular_values h⟩

theorem assemble_view {s : Pieces P} (h : Match s) (i : X × Z) :
    view i P (assemble h) = s i :=
  GermFamily.germ_ext fun x => view_germ i (assemble h) x

theorem view_injective (l : P ≤ (chart i).domain) :
    Function.Injective (view i P) := by
  intro s t e
  apply ext_views
  intro j
  obtain ⟨k,r⟩ := transition (chart j) l
  apply GermFamily.germ_ext
  intro x
  have hx : k.base x ∈ (chart i).region P := by
    change (chart i).base (k.base x) ∈ P
    rw [← r.point]
    exact x.property
  apply ((OpenPart.immersion ((chart j).region P)).stalk x).injective
  exact (pieces_match s j i _ k r x x.property hx).trans
    ((congrArg (fun a => k.stalkMap x (germ (chart i).source.R hx a)) e).trans
      (pieces_match t j i _ k r x x.property hx).symm)
end ProductPatch
end Oka.Grauert.AnalyticSpace
