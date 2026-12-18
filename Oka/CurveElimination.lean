module

public import Oka.CurveGenerators

/-! Removing one generator using a coefficient nonzero at the chosen point. The remaining sections keep their original domain. -/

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
variable [Fintype I] {s : I → Sec N U}


open PowerBound

abbrev omitOne (s : I → Sec N U) (r : I) (l : {i : I // i ≠ r}) := s l.val

theorem smaller (r : I) : Fintype.card {i : I // i ≠ r} < Fintype.card I :=
  Fintype.card_subtype_lt (x := r) (not_not.mpr rfl)

theorem remove_term (i : V ≤ U) {a : Row B.R I V} (ha : Equation N s i a)
    (r : I) {d : Coeff B.R V} (hd : d * a r = 1) (b : Row B.R I V) :
    ∃ w : Row B.R {i : I // i ≠ r} V, combine (omitOne s r) i w = combine s i b := by
  let v : Row B.R I V := fun j => b j - b r * d * a j
  have h0 : v r = 0 := by simp [v,mul_assoc,hd]
  have e : combine s i v = combine s i b := by
    unfold combine v
    simp only [sub_smul,Finset.sum_sub_distrib,mul_smul]
    unfold Equation at ha
    rw [← Finset.smul_sum,← Finset.smul_sum,ha,smul_zero,smul_zero,sub_zero]
  refine ⟨fun j => v j.val,Eq.trans ?_ e⟩
  unfold combine
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j => v j • rst N i (s j)) r,h0,zero_smul,zero_add]

theorem Spans.drop (hs : Spans s p) (b : Atlas B)
    {i : V ≤ U} (hp : p ∈ V) {a : Row B.R I V} (ha : Equation N s i a)
    (r : I) (hn : B.ev ⟨p,hp⟩ (a r) ≠ 0) : Spans (omitOne s r) p := by
  obtain ⟨W,j,hw,d,hd⟩ := local_unit b hp hn
  intro Z k hz x
  let e : W ⊓ Z ≤ Z := inf_le_right
  obtain ⟨T,l,ht,u,hu⟩ := hs (e.trans k) ⟨hw,hz⟩ (rst N e x)
  let m : T ≤ W := l.trans inf_le_left
  have h₁ : Equation N s (l.trans (e.trans k)) (cut (m.trans j) a) :=
    Equation.restrict N ha (m.trans j)
  have h₂ : ρ B.R m d * cut (m.trans j) a r = 1 := by
    simpa only [cut,map_mul,Transfer.rr,map_one] using congrArg (ρ B.R m) hd
  obtain ⟨w,he⟩ := remove_term _ h₁ r h₂ u
  exact ⟨T,l.trans e,ht,w,he.trans (hu.trans (rst_rst _ _ _ _))⟩


theorem not_minimal (h : ¬ Minimal s p) :
    ∃ (V : Opens Y) (i : V ≤ U) (hp : p ∈ V) (a : Row B.R I V),
      Equation N s i a ∧ ∃ r, B.ev ⟨p,hp⟩ (a r) ≠ 0 := by
  unfold Minimal at h
  push Not at h
  exact h

theorem minimal_generators (b : Atlas B) (h : N.IsFiniteType) (p : Y) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ (L : Type) (_ : Fintype L) (g : L → Sec N V),
      Generates N g ∧ Minimal g p := by
  let P : ℕ → Prop := fun n => ∃ (V : Opens Y), p ∈ V ∧
    ∃ (L : Type) (_ : Fintype L) (g : L → Sec N V), Fintype.card L = n ∧ Generates N g
  have hm : ∃ n, P n := by
    obtain ⟨V,hv,L,fl,g,hg⟩ := generating h p
    exact ⟨_,V,hv,L,fl,g,rfl,hg⟩
  obtain ⟨V,hv,L,fl,g,he,hg⟩ := Nat.find_spec hm
  refine ⟨V,hv,L,fl,g,hg,?_⟩
  by_contra hn
  obtain ⟨W,i,hw,a,ha,r,hr⟩ := not_minimal hn
  obtain ⟨Z,j,hz,hnz⟩ := near_nonzero hw hr
  apply Nat.find_min hm ((smaller r).trans_eq he)
  refine ⟨Z,hz,_,inferInstance,shrink (omitOne g r) (j.trans i),rfl,?_⟩
  apply generates_of_spans
  intro y hy
  exact Spans.shrink (Spans.drop (spans_of_generates hg y) b (j hy) ha r (hnz ⟨y,hy⟩)) _

end Oka.Grauert.Curve
