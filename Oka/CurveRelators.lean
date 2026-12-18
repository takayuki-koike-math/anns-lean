module

public import Oka.CurveTuples

/-! Minimal finite families of analytic relations, obtained by eliminating a row wherever one coefficient is invertible. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound Presentation
variable [Fintype I] [Fintype J]
variable {s : I → Sec N U} {i : V ≤ U}
variable {t : J → Sec (tuples B.R I) V}


def Relators (s : I → Sec N U) (i : V ≤ U) (t : J → Sec (tuples B.R I) V) : Prop :=
  (∀ r, Equation N s i (t r)) ∧
  ∀ {W : Opens Y} (j : W ≤ V) (a : Row B.R I W), Equation N s (j.trans i) a →
    ∀ y ∈ W, ∃ (Z : Opens Y) (k : Z ≤ W), y ∈ Z ∧ ∃ b : Row B.R J Z,
      combine t (k.trans j) b = (show Sec (tuples B.R I) Z from cut k a)

theorem relators_exist (h : Coherent B.R N) (s : I → Sec N U) (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∃ (L : Type) (_ : Fintype L)
      (t : L → Sec (tuples B.R I) V), Relators s i t := by
  obtain ⟨V,i,hv,L,fL,t,ht,gen⟩ := solved N U h s p hp
  refine ⟨V,i,hv,L,fL,t,ht,?_⟩
  intro W j a ha y hy
  obtain ⟨Z,k,hz,b,hb⟩ := gen W j a ha y hy
  refine ⟨Z,k,hz,b,?_⟩
  change (∑ l, b l • cut (k.trans j) (t l)) = cut k a
  funext r
  rw [Finset.sum_apply]
  exact hb r

theorem Relators.drop (ht : Relators s i t) {j : W ≤ V}
    {a : Row B.R J W} (ha : Equation (tuples B.R I) t j a)
    (r : J) {d : Coeff B.R W} (hd : d * a r = 1) :
    Relators s (j.trans i) (shrink (omitOne t r) j) := by
  refine ⟨fun l => Equation.restrict N (ht.1 l.val) j,?_⟩
  intro P k g hg y hy
  obtain ⟨T,m,hm,b,hb⟩ := ht.2 (k.trans j) g hg y hy
  have he : ρ B.R (m.trans k) d * cut (m.trans k) a r = 1 := by
    simpa only [cut,map_mul,map_one] using congrArg (ρ B.R (m.trans k)) hd
  obtain ⟨w,hw⟩ := remove_term _ (Equation.restrict _ ha (m.trans k)) r he b
  refine ⟨T,m,hm,w,?_⟩
  simpa only [combine,shrink,rst_rst] using hw.trans hb

include c in
theorem minimal_relators (h : Coherent B.R N) (s : I → Sec N U) (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∃ (L : Type) (_ : Fintype L)
      (t : L → Sec (tuples B.R I) V), Relators s i t ∧ Minimal t p := by
  let P : ℕ → Prop := fun n => ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧
    ∃ (L : Type) (_ : Fintype L) (t : L → Sec (tuples B.R I) V),
      Fintype.card L = n ∧ Relators s i t
  have hm : ∃ n, P n := by
    obtain ⟨V,i,hv,L,fL,t,ht⟩ := relators_exist h s hp
    exact ⟨_,V,i,hv,L,fL,t,rfl,ht⟩
  obtain ⟨V,i,hv,L,fL,t,he,ht⟩ := Nat.find_spec hm
  refine ⟨V,i,hv,L,fL,t,ht,?_⟩
  by_contra hn
  obtain ⟨W,j,hw,a,ha,r,hr⟩ := not_minimal hn
  obtain ⟨Z,k,hz,d,hd⟩ := local_unit c.atlas hw hr
  apply Nat.find_min hm ((smaller r).trans_eq he)
  exact ⟨Z,_,hz,_,_,_,rfl,ht.drop (Equation.restrict _ ha k) r hd⟩

end Oka.Grauert.Curve
