module

public import Oka.CutTraceCompact
public import Oka.CutInterpolation

/-! Taylor expansion in the disc variable of null sequences on a cylinder. Vanishing along vertical discs holds coefficientwise. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel Metric
open scoped Charts Entire
namespace Tube
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


scoped instance lc (V : Type) [NormedAddCommGroup V] [LocallyCompactSpace V] :
    LocallyCompactSpace (tube V) := (tube V).isOpen.locallyCompactSpace

abbrev base (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  manifold (V × ℂ) (tube V)
abbrev whole (V : Type) [TopologicalSpace V] : Opens (tube V) := ⊤
abbrev E (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Coeff (base V).R (whole V)
abbrev smooth (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :=
  Poly.smooth (tube V)
abbrev model (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :=
  hol (smooth V) (whole V)
def pt (v : V) (z : ℂ) (h : ‖z‖ < 1) : whole V := ⟨⟨(v,z),h⟩,trivial⟩
def val (a : E V) := functionOfSection (tube V) ⊤ (E := V × ℂ) a
theorem analytic (a : E V) : AnalyticOnNhd ℂ (val a) (tube V) := by
  simpa only [val,ambientOpen_top] using functionOfSection_analytic (tube V) ⊤ (E := V × ℂ) a
omit [FiniteDimensional ℂ V] in
theorem ev (a : E V) (v : V) (z : ℂ) (h : ‖z‖ < 1) :
    val a (v,z) = (base V).ev (pt v z h) a := functionOfSection_value (tube V) ⊤ a (pt v z h)

def series (a : ℕ → E V) (p : Grid) : Entire.E V :=
  Entire.ofFun (taylor (val (a p.1)) p.2) (taylor_analytic (analytic _) _)

theorem vanish {a : ℕ → E V} (p : Grid) (v : V)
    (h : ∀ z : ℂ, ‖z‖ < 1 → val (a p.1) (v,z) = 0) :
    Entire.val (series a p) v = 0 := by
  have hz : (fun z => val (a p.1) (v,z)) =ᶠ[𝓝 (0:ℂ)] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z he
    exact h z (by simpa using he)
  change _ * iteratedDeriv p.2 (fun z => val (a p.1) (v,z)) 0 = (0:ℂ)
  rw [hz.iteratedDeriv_eq p.2]
  simp

theorem rapid {a : ℕ → E V} (h : (model V).zero a) :
    (hol (Poly.smooth (Entire.domain V)) (Entire.Region V)).rapid (series a) := by
  have hx := (hol_zero (smooth V) a).mp h
  apply (hol_rapid _ _).mpr
  intro K r hr hl
  let u (p : K × sphere (0:ℂ) r) : whole V :=
    pt p.1.val.val.val p.2.val ((show ‖p.2.val‖ = r from by simp).trans_lt hl)
  have hu : Continuous u :=
    (((continuous_subtypeVal.comp (continuous_subtypeVal.comp
      (continuous_subtypeVal.comp continuous_fst))).prodMk
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).subtype_mk _
  let S : Compacts (whole V) := ⟨range u,isCompact_range hu⟩
  refine ⟨fun i => ‖samples (base V) _ (a i) S‖,fun _ => norm_nonneg _,
    tendsto_zero_iff_norm_tendsto_zero.mp (hx S),fun i n p => ?_⟩
  apply taylor_bound (analytic (a i)) p.val.val.val hr hl _ n
  intro z hz
  have eq : val (a i) (p.val.val.val,z) = (base V).ev (u (p,⟨z,hz⟩)) (a i) :=
    functionOfSection_value (tube V) ⊤ (a i) (u (p,⟨z,hz⟩))
  exact (congrArg (‖·‖) eq).trans_le <|
    ContinuousMap.norm_coe_le_norm (samples (base V) _ (a i) S) ⟨_,mem_range_self _⟩

end Tube

end Oka.Grauert.Cut
