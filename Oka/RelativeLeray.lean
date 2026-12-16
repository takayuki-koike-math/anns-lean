module

public import Oka.SupportExcision

/-! Relative comparison for a finite cover carrying the support inside an arbitrary open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech.Link
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
open Resolution
variable {J : InjectiveResolution M} {r q : ℕ}



variable {x x' : Co (syz J n) Ω U l (q+1)} {z z' : Sec (syz J r) U}



theorem forward_carried (hc : Carries M U (l.toFinset.sup Ω)) (hr : n+q = r)
    (hx : δ x = 0) : ∃ z : Sec (syz J r) U, Link J Ω U l x z := by
  induction q generalizing n with
  | zero =>
    rw [Nat.add_zero] at hr
    subst r
    let D := U ⊓ l.toFinset.sup Ω
    let i : D ≤ U := inf_le_left
    obtain ⟨t,ht⟩ := cycle_lift (res le_rfl i x) (by rw [δ_res,hx,res_zero]) inf_le_right
    obtain ⟨z,hz⟩ := hc.restrict.extend J i t
    refine ⟨z,?_⟩
    have e : δ (aug Ω l z) = x := by
      have he : res le_rfl i (δ (aug Ω l z)) = res le_rfl i x := by
        rw [← δ_res,show res le_rfl i (aug Ω l z) = aug Ω l t from at_zero _ _ hz,ht]
      funext u
      obtain ⟨a,ha⟩ := indices_nonempty u
      have hu : area Ω U u ≤ D := by
        rw [area_eq]
        exact inf_le_inf_left U ((Finset.inf_le ha).trans (Finset.le_sup (indices_sub u ha)))
      have j : area Ω U u ≤ area Ω D u := by
        rw [area_eq,area_eq]
        exact le_inf (by rwa [← area_eq]) inf_le_right
      simpa only [res,rst_rst,rst_id] using congrArg (rst _ j) (congrFun he u)
    rw [← e]
    exact .base _
  | succ q ih =>
    obtain ⟨y,hy⟩ := Cech.row_exact (act (inc J n) x) (by rw [δ_act,hx,act_zero])
    obtain ⟨z,hz⟩ := ih (n := n+1) (x := act (proj J n) y) (by omega)
      (by rw [δ_act,hy,proj_inc_zero])
    exact ⟨z,.next y hy hz⟩

theorem boundary_carried (h : Link J Ω U l x z) (hc : Carries M U (l.toFinset.sup Ω))
    (hx : Coboundary J n x) : Boundary J r z := by
  let i : U ⊓ l.toFinset.sup Ω ≤ U := inf_le_left
  apply hc.restrict.boundary J i
  apply (h.restrict le_rfl i).boundary inf_le_right
  obtain ⟨y,hy,hb⟩ := hx
  refine ⟨res le_rfl i y,by rw [δ_res,hy],?_⟩
  cases q with
  | succ => trivial
  | zero =>
    change Boundary J n (rst _ i (y .nil))
    change Boundary J n (y .nil) at hb
    cases n with
    | zero => rw [show y .nil = 0 from hb,rst_zero]; rfl
    | succ n =>
      obtain ⟨w,hw⟩ := hb
      change action (proj J n) U w = y .nil at hw
      exact ⟨rst _ i w,by rw [action_res,hw]⟩

end Oka.Grauert.Cech.Link
