module

public import Oka.TruncatedInjection

/-! The short exact sequence linking the quotients by two factors and their product. -/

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


variable (d : s = t*w)

theorem multiply_reduce : multiply T M e ≫ reduce T (𝟙 M) d = 0 := by
  rw [← cancel_epi (cokernel.π (times T M t)),← Category.assoc,π_multiply,
    Category.assoc,π_reduce,Category.id_comp,cokernel.condition,comp_zero]

abbrev window :=
  ShortComplex.mk _ _ (multiply_reduce T M e d)

theorem window_exact : (window T M e d).Exact := by
  apply (Transfer.exact_iff _).mpr
  intro U x hx p hp
  obtain ⟨V,i,hv,y,hy⟩ := epi_lifts (cokernel.π (times T M s)) inferInstance U x p hp
  have he : action (cokernel.π (times T M w)) V y = 0 := by
    change action (reduce T (𝟙 M) d) U x = 0 at hx
    rw [← Category.id_comp (cokernel.π (times T M w)),← π_reduce T (𝟙 M) d,
      ← action_comp,hy,action_res,hx,rst_zero]
  obtain ⟨W,j,hw,z,hz⟩ :=
    (Transfer.exact_iff _).mp (ShortComplex.exact_cokernel (times T M w)) V _ he p hv
  refine ⟨W,j.trans i,hw,action (cokernel.π (times T M t)) W z,?_⟩
  change action (multiply T M e) W _ = _
  change action (times T M w) W _ = _ at hz
  rw [action_comp,π_multiply,← action_comp,hz,action_res,hy,rst_rst]

theorem window_short (hw : Mono (times T M w)) : (window T M e d).ShortExact :=
  ShortComplex.ShortExact.mk' (window_exact T M e d) (multiply_mono T M e hw)
    (reduce_epi T (𝟙 M) d)

end Oka.Grauert.Truncation
