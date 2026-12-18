module

public import Oka.CurveFibreDimension

/-! Independence of germs persists for coherent coefficients. A nonzero relation eliminates a generator on a punctured neighbourhood. -/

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

variable [Fintype I] {s : I → Sec N U}


theorem independent_near (h : Coherent B.R N) (hp : p ∈ U)
    (hi : Independent s p) :
    ∃ (V : Opens Y), V ≤ U ∧ p ∈ V ∧ ∀ y ∈ V, Independent s y := by
  obtain ⟨V,i,hv,L,fL,G,hG,hgen⟩ := solved N U h s p hp
  choose W j hw hj using fun l => hi i hv (G l) (hG l)
  obtain ⟨Z,k,hz,l⟩ := refine_all hv hw
  refine ⟨Z,k.trans i,hz,?_⟩
  intro y hy A u hA a ha
  let m : A ⊓ Z ≤ A := inf_le_left
  let n : A ⊓ Z ≤ V := inf_le_right.trans k
  obtain ⟨P,d,hd,b,hb⟩ := hgen _ n (cut m a) (Equation.restrict N ha m) y ⟨hA,hy⟩
  refine ⟨P,d.trans m,hd,?_⟩
  funext r
  have hh (t : L) : ρ B.R (d.trans n) (G t r) = 0 := by
    let e : P ≤ W t := (d.trans inf_le_right).trans (l t)
    have he : ρ B.R (j t) (G t r) = 0 := congrFun (hj t) r
    rw [← Transfer.rr e (j t),he,map_zero]
  have hv' := hb r
  simp only [cut,hh,mul_zero,Finset.sum_const_zero,Transfer.rr] at hv'
  exact hv'.symm

include c in
theorem pivot (hn : ¬ Independent s p) :
    ∃ (V : Opens Y), V ≤ U ∧ p ∈ V ∧ ∃ r : I, ∀ y ∈ V, y ≠ p →
      Spans s y → Spans (omitOne s r) y := by
  apply Classical.byContradiction
  intro he
  apply hn
  intro W j hw a ha
  have hs (r : I) : ∃ (Z : Opens Y) (k : Z ≤ W), p ∈ Z ∧ ρ B.R k (a r) = 0 := by
    obtain ⟨Z,k,hz,e|e⟩ := c.zero_or_isolated hw (a r)
    · exact ⟨Z,k,hz,e⟩
    exact False.elim (he ⟨Z,k.trans j,hz,r,fun y hy hne hg =>
      Spans.drop hg c.atlas (k hy) ha r (e ⟨y,hy⟩ hne)⟩)
  choose V i hv hi using hs
  obtain ⟨Z,k,hz,l⟩ := refine_all hw hv
  refine ⟨Z,k,hz,?_⟩
  funext r
  change ρ B.R k (a r) = 0
  rw [← Transfer.rr (l r) (i r),hi,map_zero]

theorem Independent.shrink (h : Independent s p) (i : V ≤ U) :
    Independent (shrink s i) p :=
  fun j hp a ha => h _ hp a ((equation_shrink i j a).mp ha)

end Oka.Grauert.Curve
