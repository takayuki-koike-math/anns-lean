module

public import Oka.CurveFibre

/-! Every relation in the vector-space fibre lifts to a local analytic relation on generators. -/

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
open ComplexStalk PowerBound
variable [Fintype I] {s : I → Sec N U}


def constants (U : Opens Y) (a : I → ℂ) : Row B.R I U :=
  fun j => ρ B.R le_top (c.atlas.scalars (a j))

omit [Fintype I] in
theorem evaluate_constants (hp : p ∈ U) (a : I → ℂ) (j : I) :
    B.ev ⟨p,hp⟩ (constants c U a j) = a j := by
  rw [constants,B.res,c.atlas.ev_scalars]

theorem linear_lift (hp : p ∈ U) (a : I → ℂ) :
    point c N hp (combine s le_rfl (constants c U a)) = fromRows c s hp a := by
  rw [point_combine]
  simp only [evaluate_constants]

theorem germ_expansion (hp : p ∈ U) (hs : Spans s p)
    (x : G c.atlas.scalars N p) :
    ∃ (V : Opens Y) (i : V ≤ U) (hv : p ∈ V) (a : Row B.R I V),
      germ c.atlas.scalars N hv (combine s i a) = x := by
  obtain ⟨W,j,hw,t,rfl⟩ := repr x hp
  obtain ⟨V,k,hv,a,ha⟩ := hs j hw t
  exact ⟨V,k.trans j,hv,a,by rw [ha,at_res]⟩

theorem relation_lift (hp : p ∈ U) (hs : Spans s p)
    {a : I → ℂ} (ha : fromRows c s hp a = 0) :
    ∃ (V : Opens Y) (i : V ≤ U) (hv : p ∈ V) (r : Row B.R I V),
      Equation N s i r ∧ ∀ l, B.ev ⟨p,hv⟩ (r l) = a l := by
  rw [← linear_lift c hp] at ha
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp ha
  obtain ⟨V,i,hv,b,rfl⟩ := germ_expansion c hp hs x
  rw [scale_germ] at hx
  obtain ⟨W,hw,j,k,hk⟩ := common hx
  let z := ρ B.R (le_top (a := W)) (c.parameter p)
  refine ⟨W,k,hw,fun l => constants c W a l - z * ρ B.R j (b l),?_,?_⟩
  · have he : z • combine s k (cut j b) = combine s k (constants c W a) := by
      rw [rst_smul,Transfer.rr,← combine_cut s i j,← combine_cut s le_rfl k] at hk
      have ec : cut k (constants c U a) = constants c W a := by
        funext l
        exact Transfer.rr _ _ _
      rw [ec] at hk
      exact hk
    unfold Equation
    simp only [sub_smul,Finset.sum_sub_distrib,mul_smul,← Finset.smul_sum]
    exact sub_eq_zero.mpr he.symm
  · intro l
    rw [map_sub,evaluate_constants,map_mul,show B.ev ⟨p,hw⟩ z = 0 from
      (c.eval _ _).trans (sub_self _),zero_mul,sub_zero]

theorem injective (hp : p ∈ U) (hs : Spans s p) (h : Minimal s p) :
    Function.Injective (fromRows c s hp) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨V,i,hv,r,hr,he⟩ := relation_lift c hp hs ha
  exact funext fun j => (he j).symm.trans (h i hv r hr j)

end Oka.Grauert.Curve
