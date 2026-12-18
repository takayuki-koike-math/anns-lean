module

public import Oka.AnalyticSpacePatchSheaf

/-! Restriction from the glued sheaf to any chart as a morphism of sheaves of rings. -/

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

variable (i : X × Z)

theorem realizes (s : Coeff (sheaf X Z) P) :
    ∃ a : Coeff (chart i).source.R ((chart i).region P),
      ∀ x : (chart i).region P, germ (chart i).source.R x.property a = atChart i x s :=
  (show sections P from s).property.1 i

def read (P : Opens (X × Z)) (s : Coeff (sheaf X Z) P) :=
  (realizes i s).choose

theorem read_germ (s : Coeff (sheaf X Z) P) (x : (chart i).region P) :
    germ (chart i).source.R x.property (read i P s) = atChart i x s :=
  (realizes i s).choose_spec x

def view (P : Opens (X × Z)) : Coeff (sheaf X Z) P →+*
    Coeff (chart i).source.R ((chart i).region P) where
  toFun := read i P
  map_zero' := GermFamily.germ_ext fun x =>
    (read_germ i _ x).trans ((map_zero _).trans (map_zero _).symm)
  map_one' := GermFamily.germ_ext fun x =>
    (read_germ i _ x).trans ((map_one _).trans (map_one _).symm)
  map_add' a b := by
    apply GermFamily.germ_ext
    intro x
    rw [read_germ,map_add,map_add,read_germ,read_germ]
  map_mul' a b := by
    apply GermFamily.germ_ext
    intro x
    rw [read_germ,map_mul,map_mul,read_germ,read_germ]

theorem view_germ (s : Coeff (sheaf X Z) P) (x : (chart i).region P) :
    germ (chart i).source.R x.property (view i P s) = atChart i x s := read_germ i _ x

theorem view_res (l : Q ≤ P) (s : Coeff (sheaf X Z) P) :
    ρ (chart i).source.R (pre_le (chart i).base l) (view i P s) =
      view i Q (ρ (sheaf X Z) l s) := by
  apply GermFamily.germ_ext
  intro x
  rw [StalkRing.restrict,view_germ i _ x,at_res]
  exact view_germ i s ⟨x.val,l x.property⟩

def arrow : Ringed.Arrow (chart i).source.R (sheaf X Z) (chart i).base where
  hom := {
    app U := RingCat.ofHom (view i U.unop)
    naturality := by
      intro U V l
      apply RingCat.hom_ext
      ext s
      exact (view_res i l.unop.le s).symm }

theorem pull_view (s : Coeff (sheaf X Z) P) : pull (arrow i) P s = view i P s := rfl
end ProductPatch
end Oka.Grauert.AnalyticSpace
