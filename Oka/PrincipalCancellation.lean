module

public import Oka.PrincipalTorsionLocal

/-! On the same open set, multiplication is injective on all later images and for all further powers. -/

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


theorem cancel_power (i : U ≤ offSupport (ann T M s)) (k : ℕ) (t : Sec M U)
    (ht : action (times T M (s^k)) U t = 0) : t = 0 := by
  induction k with
  | zero =>
    rw [pow_zero,times_one] at ht
    exact ht
  | succ k ih =>
    rw [pow_succ,times_mul,← action_comp] at ht
    obtain ⟨u,hu⟩ := SiteSections.exists_kernelSection (times T M s) U _ ht
    apply ih
    change action (kernel.ι (times T M s)) U u = _ at hu
    rw [← hu,zero_off _ i u,map_zero]

instance down_mono (e : a = b*d) : Mono (down T M e) :=
  mono_of_mono_fac (down_inc T M e)

theorem off_up {n m k : ℕ} (hm : n ≤ m) (e : a = (s^m)*(s^k))
    (h : x ∈ offSupport (obstruct T M s n)) : x ∉ moduleSupport (kernel (up T M e)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  let j := kernel.ι (up T M e)
  let r := down T M (pow_add s n l)
  intro hz
  apply hz
  refine ⟨_,h,?_⟩
  intro U i t
  have he : action (times T (P T M (s^(n+l))) (s^k)) U (action j U t) = 0 := by
    rw [← up_down T M e,← action_comp,action_null (kernel.condition _),map_zero]
  apply Cech.inj (inferInstance : Mono j) U
  apply Cech.inj (inferInstance : Mono r) U
  rw [map_zero,map_zero]
  apply cancel_power T (P T M (s^n)) s i k
  rw [action_comp,← natural,← action_comp,he,map_zero]

theorem support_kernel {N L : SheafOfModules.{0} R} (a : N ⟶ L) :
    moduleSupport (kernel a) ⊆ moduleSupport N := by
  apply support_le
  intro U i t
  apply Cech.inj (inferInstance : Mono (kernel.ι a)) U
  rw [map_zero]
  exact zero_off N i _

end Oka.Grauert.Principal
