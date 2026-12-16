module

public import Oka.SyzygyPushforward
public import Oka.SyzygyComputation
public import Oka.ConvexThickening

/-! Two short exact sequences comparing direct images of syzygies, boundaries and cohomology sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R} (J : InjectiveResolution M) (q : ℕ)

abbrev cycles := push σ (syz J q)
abbrev terms := push σ (term J q)
abbrev boundaries := kernel (Cech.π σ J (q+1))
abbrev fromTerm : terms σ J q ⟶ cycles σ J (q+1) := (direct σ).map (proj J q)
abbrev toTerm : cycles σ J q ⟶ terms σ J q := (direct σ).map (inc J q)

theorem epi_class : Epi (Cech.π σ J q) := epi_of_lifts _ (fun _ => Cech.lift_class σ J q)

theorem zero_class : fromTerm σ J q ≫ Cech.π σ J (q+1) = 0 := by
  ext U x
  change action (Cech.π σ J (q+1)) U.unop (action (fromTerm σ J q) U.unop x) = 0
  exact Cech.global_boundary σ _ ⟨upstairs σ _ U.unop x,rfl⟩

def toBoundary : terms σ J q ⟶ boundaries σ J q :=
  kernel.lift _ _ (zero_class σ J q)

theorem factor : toBoundary σ J q ≫ kernel.ι (Cech.π σ J (q+1)) = fromTerm σ J q :=
  kernel.lift_ι _ _ _

theorem epi_boundary : Epi (toBoundary σ J q) := by
  apply (ShortComplex.exact_iff_epi_kernel_lift
    (ShortComplex.mk _ _ (zero_class σ J q))).mp
  apply (Transfer.exact_iff _).mpr
  intro D x hx p hp
  obtain ⟨V,i,hv,y,hy⟩ := (Cech.quotient_zero σ x).mp hx p hp
  exact ⟨V,i,hv,(upstairs σ (term J q) V).symm y,hy⟩

def toBoundaries : ShortComplex (SheafOfModules.{0} S) :=
  ShortComplex.mk (toTerm σ J q) (toBoundary σ J q) (by
    rw [← cancel_mono (kernel.ι (Cech.π σ J (q+1))),Category.assoc,factor,zero_comp]
    change (direct σ).map (row J q).f ≫ (direct σ).map (row J q).g = 0
    rw [← Functor.map_comp,ShortComplex.zero,Functor.map_zero])

def toCohomology : ShortComplex (SheafOfModules.{0} S) :=
  ShortComplex.mk _ _ (kernel.condition (Cech.π σ J (q+1)))

theorem second_exact : (toCohomology σ J q).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) (inferInstanceAs
    (Mono (kernel.ι (Cech.π σ J (q+1))))) (epi_class σ J _)

theorem mono_cycles : Mono (toTerm σ J q) := by
  constructor
  intro L u v e
  ext U x
  exact Cech.inj (inc_mono J q) (pre f U.unop)
    (congrArg (fun t : L ⟶ terms σ J q => action t U.unop x) e)

theorem first_exact : (toBoundaries σ J q).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (mono_cycles σ J q) (epi_boundary σ J q)
  apply (Transfer.exact_iff _).mpr
  intro D t ht p hp
  change action (toBoundary σ J q) D t = 0 at ht
  have h : action (fromTerm σ J q) D t = 0 := by
    rw [← factor,← action_comp,ht,map_zero]
  have he : action (d J q) (pre f D) (upstairs σ _ D t) = 0 := by
    change action (proj J q) (pre f D) (upstairs σ _ D t) = 0 at h
    rw [← proj_inc,← action_comp,h,map_zero]
  obtain ⟨v,hv⟩ := Cech.inc_of_cycle J q _ he
  exact ⟨D,le_rfl,hp,(upstairs σ _ D).symm v,hv.trans (rst_id _ _).symm⟩
end Oka.Grauert.Leray
