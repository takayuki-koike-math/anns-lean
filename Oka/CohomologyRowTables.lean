module

public import Oka.CohomologyRowJoint
public import Oka.CohomologyRowActive

/-! Simultaneous rank tables and compact bounds in both complex indices and in fibre degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 98000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {τ : Type} {A B : τ → HomologicalComplex (SheafOfModules.{0} X.R) c}

variable (t : ProperFamily f A)
include t

theorem ProperFamily.zero (p : τ) (h : y ∉ region f (A p)) (r : ι) (q : ℕ) :
    profile f (A p) y r q = 0 :=
  (t.term p).profile_off r (fun e => h (mem_iUnion.mpr ⟨r,e⟩)) q

theorem ProperFamily.profiles : Stratified Y (fun y p => profile f (A p) y) :=
  Stratified.locally_finite (J := fun p => profile f (A p))
    (fun p => (t.term p).stratified) t.locally_finite fun p _ _ h l =>
      funext fun r => funext fun q => (t.zero p h r q).trans (t.zero p l r q).symm

theorem ProperFamily.maps (l : ∀ p, ProperTerms f (B p)) (v : ∀ p, A p ⟶ B p) :
    Stratified Y (fun y p => ranks f (v p) y) := by
  refine Stratified.locally_finite (J := fun p => ranks f (v p))
    (fun p => ranks_stratified (t.term p) (l p) (v p)) t.locally_finite ?_
  intro p x y a b
  funext r q
  exact (Nat.eq_zero_of_le_zero ((ranks_le (t.term p) (v p) x r q).trans_eq
    (t.zero p a r q))).trans (Nat.eq_zero_of_le_zero
      ((ranks_le (t.term p) (v p) y r q).trans_eq (t.zero p b r q))).symm

theorem ProperFamily.active_compact {U : Set Y} (h : IsCompact U) :
    (⋃ y ∈ U, {x : τ × ι × ℕ | x.2 ∈ active f (A x.1) y}).Finite := by
  have d := t.locally_finite.finite_nonempty_inter_compact h
  refine (d.biUnion (t := fun p => (fun e => (p,e)) '' ⋃ y ∈ U, active f (A p) y)
    (fun p _ => ((t.term p).active_compact h).image _)).subset ?_
  rintro ⟨p,r,q⟩ e
  obtain ⟨y,b,l⟩ := mem_iUnion₂.mp e
  change dimension f ((A p).X r) q y ≠ 0 at l
  have a : y ∈ region f (A p) := by
    refine mem_iUnion.mpr ⟨r,?_⟩
    by_contra z
    exact l (Generic.zero_off ((t.term p).proper _) ((t.term p).coherent _) z _)
  exact mem_iUnion₂.mpr ⟨p,⟨y,a,b⟩,(r,q),mem_iUnion₂.mpr ⟨y,b,l⟩,rfl⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Row
