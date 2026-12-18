module

public import Oka.AnalyticSpaceRepresentSheaf

/-! Projection from a glued section onto a chart defines a morphism of sheaves of rings. -/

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

variable (i : Y)

theorem realizes (s : Coeff (sheaf c) P) :
    ∃ a : Coeff (c.chart i).source.R ((c.chart i).area P),
      ∀ x : (c.chart i).area P, germ (c.chart i).source.R x.property a = atChart c i x s :=
  (show sections c P from s).property.1 i

def read (P : Opens (Points F)) (s : Coeff (sheaf c) P) :=
  (realizes c i s).choose

theorem read_germ (s : Coeff (sheaf c) P) (x : (c.chart i).area P) :
    germ (c.chart i).source.R x.property (read c i P s) = atChart c i x s :=
  (realizes c i s).choose_spec x

def view (P : Opens (Points F)) : Coeff (sheaf c) P →+*
    Coeff (c.chart i).source.R ((c.chart i).area P) where
  toFun := read c i P
  map_zero' := GermFamily.germ_ext fun x =>
    (read_germ c i _ x).trans ((map_zero _).trans (map_zero _).symm)
  map_one' := GermFamily.germ_ext fun x =>
    (read_germ c i _ x).trans ((map_one _).trans (map_one _).symm)
  map_add' a b := by
    apply GermFamily.germ_ext
    intro x
    rw [read_germ,map_add,map_add,read_germ,read_germ]
  map_mul' a b := by
    apply GermFamily.germ_ext
    intro x
    rw [read_germ,map_mul,map_mul,read_germ,read_germ]

theorem view_germ (s : Coeff (sheaf c) P) (x : (c.chart i).area P) :
    germ (c.chart i).source.R x.property (view c i P s) = atChart c i x s := read_germ c i _ x

theorem view_res (l : Q ≤ P) (s : Coeff (sheaf c) P) :
    ρ (c.chart i).source.R (pre_le (c.chart i).base l) (view c i P s) =
      view c i Q (ρ (sheaf c) l s) := by
  apply GermFamily.germ_ext
  intro x
  rw [StalkRing.restrict,view_germ c i _ x,at_res]
  exact view_germ c i s ⟨x.val,l x.property⟩

def arrow : Ringed.Arrow (c.chart i).source.R (sheaf c) (c.chart i).base where
  hom := {
    app U := RingCat.ofHom (view c i U.unop)
    naturality := by
      intro U V l
      apply RingCat.hom_ext
      ext s
      exact (view_res c i l.unop.le s).symm }

theorem pull_view (s : Coeff (sheaf c) P) : Transfer.pull (arrow c i) P s = view c i P s := rfl
end Problem.Cover
end Oka.Grauert.AnalyticSpace
