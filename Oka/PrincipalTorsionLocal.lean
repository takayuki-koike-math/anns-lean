module

public import Oka.PrincipalTransitions
public import Oka.StalkVanish
public import Oka.BoundedTorsionLayers

/-! A pointwise torsion bound gives an open neighbourhood where the parameter is regular on a large principal power. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Parameter
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (T : Thickening R A) (M : SheafOfModules.{0} R) (s : Coeff R ⊤)
variable {a b d : Coeff R ⊤} {U V W : Opens X} {x : X}


open PowerBound

abbrev obstruct (n : ℕ) := ann T (P T M (s^n)) s

/-- The torsion bound at one point removes the obstruction there. -/
theorem off_obstruct (hM : Coherent R M) {n : ℕ} (h : Holds x M s n) :
    x ∉ moduleSupport (obstruct T M s n) := by
  have hc := coherent T M (s^n) hM
  apply Relative.off_of_germs (kernel_coherent _ hc hc).1
  intro U hx t
  let j := kernel.ι (times T (P T M (s^n)) s)
  obtain ⟨V,i,hv,y,hy⟩ := epi_lifts (onto T M (s^n)) inferInstance U (action j U t) x hx
  have he : powAct (M := M) s (n+1) y = 0 := by
    change action (times T M (s^(n+1))) V y = 0
    rw [pow_succ,times_mul,← onto_inc T M (s^n),Category.assoc,← natural,
      ← action_comp,← action_comp,hy,action_res]
    have he := action_null (kernel.condition (times T (P T M (s^n)) s)) t
    change action (times T (P T M (s^n)) s) U (action j U t) = 0 at he
    rw [he,rst_zero,map_zero]
  obtain ⟨W,k,hw,he'⟩ := h hv y (n+1) he
  refine ⟨W,hw,k.trans i,?_⟩
  apply Cech.inj (inferInstance : Mono j) W
  apply Cech.inj (inferInstance : Mono (inc T M (s^n))) W
  rw [map_zero,map_zero,action_res,← rst_rst _ k i,← hy,← action_res,
    action_comp,onto_inc]
  exact he'

theorem regular_power_near (hM : Coherent R M) (a : Atlas A) (x : X) :
    ∃ n, x ∈ offSupport (obstruct T M s n) := by
  obtain ⟨n,hn⟩ := bounded T a x s hM.1
  exact ⟨n,off_obstruct T M s hM hn⟩

end Oka.Grauert.Principal
