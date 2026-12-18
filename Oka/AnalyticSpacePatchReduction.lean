module

public import Oka.AnalyticSpacePatchReduced
public import Oka.RingedChartNil

/-! The reduction morphism on the product, and its compatibility with chart restrictions. -/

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

def redSection (s : Coeff (sheaf X Z) P) : Coeff (functions X Z).R P :=
  (reduced_section s).choose

theorem ev_redSection (s : Coeff (sheaf X Z) P) (p : P) :
    (functions X Z).ev p (redSection s) = residue p s :=
  (reduced_section s).choose_spec p

def reduction (P : Opens (X × Z)) :
    Coeff (sheaf X Z) P →+* Coeff (functions X Z).R P where
  toFun := redSection
  map_zero' := (functions X Z).ext fun x =>
    (ev_redSection _ x).trans ((map_zero _).trans (map_zero _).symm)
  map_one' := (functions X Z).ext fun x =>
    (ev_redSection _ x).trans ((map_one _).trans (map_one _).symm)
  map_add' _ _ := by
    apply (functions X Z).ext
    intro p
    rw [ev_redSection,map_add,map_add,ev_redSection,ev_redSection]
  map_mul' _ _ := by
    apply (functions X Z).ext
    intro p
    rw [ev_redSection,map_mul,map_mul,ev_redSection,ev_redSection]

theorem reduction_res (l : Q ≤ P) (s : Coeff (sheaf X Z) P) :
    reduction Q (ρ _ l s) = ρ _ l (reduction P s) := by
  apply (functions X Z).ext
  intro p
  exact (ev_redSection _ p).trans ((residue_res l p s).trans
    ((ev_redSection s _).symm.trans ((functions X Z).res l p _).symm))

def π (X Z : AnalyticSpace) : sheaf X Z ⟶ (functions X Z).R where
  hom := {
    app P := RingCat.ofHom (reduction P.unop)
    naturality := by
      intro U V l
      apply RingCat.hom_ext
      exact RingHom.ext fun s => reduction_res l.unop.le s }

theorem reductionChart (i : X × Z) :
    Ringed.ReductionChart (arrow i) (chart i).source.T (hol (chart i)) (π X Z) where
  toOpenChart := openChart i
  square P s := by
    apply (chart i).source.A.ext
    intro x
    exact (eval_germ (chart i).source.T x.property _).symm.trans
      ((residue_view (i := i) x ⟨_,x.property⟩ rfl s).trans
        ((ev_redSection s _).symm.trans ((hol (chart i)).ev _ x).symm))
end ProductPatch
end Oka.Grauert.AnalyticSpace
