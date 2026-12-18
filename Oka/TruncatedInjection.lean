module

public import Oka.IteratedQuotient
public import Oka.CoherentMaps
public import Oka.ParameterZeroth

/-! Cancellation by a regular element embeds adjacent truncated modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Truncation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
open Parameter
variable (T) (M : SheafOfModules.{0} R)
variable {s t w : Coeff R ⊤} (e : s = w*t)


theorem multiply_mono (hw : Mono (times T M w)) : Mono (multiply T M e) := by
  let d := times T M w ≫ cokernel.π (times T M s)
  have hz : times T M t ≫ d = 0 := by
    unfold d
    rw [← Category.assoc,← times_mul,T.comm t w,← e,cokernel.condition]
  have he : (ShortComplex.mk _ _ hz).Exact := by
    apply (Transfer.exact_iff _).mpr
    intro U x hx p hp
    change action d U x = 0 at hx
    unfold d at hx
    rw [← action_comp] at hx
    obtain ⟨V,i,hv,y,hy⟩ :=
      (Transfer.exact_iff _).mp (ShortComplex.exact_cokernel (times T M s)) U _ hx p hp
    refine ⟨V,i,hv,y,?_⟩
    change action (times T M t) V y = _
    apply Cech.inj hw V
    rw [action_comp,← times_mul,T.comm t w,← e,action_res]
    exact hy
  exact he.mono_cokernelDesc

end Oka.Grauert.Truncation
