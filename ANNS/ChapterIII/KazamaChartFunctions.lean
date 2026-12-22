module

public import ANNS.ChapterIII.KazamaBarrier

/-! # ANNS III.2.199. Holomorphic function coordinates of a cell as sections on the restricted space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (C : Cell a)

abbrev geo := (atlas A hu).object.restrict (region A hu C)

def chartPoint (v : region A hu C) : ℂ × ℂ := (parametrization A hu C).symm v.val

theorem chartPoint_mem (v : region A hu C) : chartPoint A hu C v ∈ C.D :=
  (parametrization A hu C).map_target v.property

theorem chartPoint_cont : Continuous (chartPoint A hu C) :=
  continuousOn_iff_continuous_domRestrict.mp (parametrization A hu C).continuousOn_symm

theorem chartPoint_eq (v : region A hu C) : π A hu (chartPoint A hu C v) = v.val :=
  (parametrization A hu C).right_inv v.property

theorem chartPoint_injective : Injective (chartPoint A hu C) := by
  intro v w h
  exact Subtype.ext ((chartPoint_eq A hu C v).symm.trans
    ((congrArg (π A hu) h).trans (chartPoint_eq A hu C w)))

theorem chartPoint_at (hx : x ∈ C.D) :
    chartPoint A hu C ⟨π A hu x,in_region A hu C hx⟩ = x :=
  (parametrization A hu C).left_inv hx

theorem regular_from_chart (h : AnalyticOnNhd ℂ F C.D) :
    ∀ y ∈ region A hu C,(atlas A hu).Good (F ∘ (parametrization A hu C).symm) y := by
  rintro _ ⟨x,hx,rfl⟩
  apply (good_iff A hu _ (C.sub hx)).mpr
  apply (h x hx).congr
  filter_upwards [C.op.eventually_mem hx] with z hz
  exact congrArg F ((parametrization A hu C).left_inv hz).symm

def makeSection (h : AnalyticOnNhd ℂ F C.D) : (atlas A hu).Ring (region A hu C) :=
  (atlas A hu).ofGood _ _ (regular_from_chart A hu C h)

theorem makeSection_eval (h : AnalyticOnNhd ℂ F C.D) (v : region A hu C) :
    (makeSection A hu C h).val v = F (chartPoint A hu C v) := rfl

theorem makeSection_at (h : AnalyticOnNhd ℂ F C.D) (hx : x ∈ C.D) :
    (makeSection A hu C h).val ⟨π A hu x,in_region A hu C hx⟩ = F x :=
  congrArg F (chartPoint_at A hu C hx)

theorem global_chart (h : AnalyticOnNhd ℂ F C.D) :
    ∃ b : Sections (geo A hu C).space ⊤,∀ v : region A hu C,
      (geo A hu C).value (U:=⊤) ⟨v,trivial⟩ b = F (chartPoint A hu C v) := by
  obtain ⟨b,e⟩ := globalize (R:=(atlas A hu).object) (W:=region A hu C) (makeSection A hu C h)
  exact ⟨b,fun v => (e v).trans ((Atlas.value _ v).trans (makeSection_eval A hu C h v))⟩

theorem separates : SeparatesPoints (geo A hu C) := by
  intro v w hv
  obtain ⟨b,i⟩ := global_chart A hu C (F:=Prod.fst) (fun _ _ => analyticAt_fst)
  obtain ⟨d,j⟩ := global_chart A hu C (F:=Prod.snd) (fun _ _ => analyticAt_snd)
  by_cases t : (chartPoint A hu C v).1 = (chartPoint A hu C w).1
  · exact ⟨d,fun l => hv (chartPoint_injective A hu C (Prod.ext t
      ((j v).symm.trans (l.trans (j w)))))⟩
  exact ⟨b,fun l => t ((i v).symm.trans (l.trans (i w)))⟩

theorem hull_coord {D : Set ℂ} (h : AnalyticOnNhd ℂ F C.D) (d : MapsTo F C.D D)
    (K : Set (region A hu C)) (k : IsCompact K) :
    let H := HolomorphicHull (geo A hu C) K
    IsCompact (closure ((F ∘ chartPoint A hu C) '' H)) ∧
      closure ((F ∘ chartPoint A hu C) '' H) ⊆ D := by
  have val (G : ℂ × ℂ → ℂ) (g : AnalyticOnNhd ℂ G C.D) (r : ℝ)
      (b : ∀ v ∈ K, ‖G (chartPoint A hu C v)‖ ≤ r) :
      ∀ v ∈ HolomorphicHull (geo A hu C) K, ‖G (chartPoint A hu C v)‖ ≤ r := by
    obtain ⟨f,e⟩ := global_chart A hu C g
    intro v hv
    rw [← e v]
    exact hv f r (fun x hx => by rw [e x];exact b _ hx)
  refine bounded_coordinate (F ∘ chartPoint A hu C)
    (h.continuousOn.comp_continuous (chartPoint_cont A hu C) (chartPoint_mem A hu C))
    (fun v => d (chartPoint_mem A hu C v)) k (val F h) ?_
  intro z hz
  exact val (fun x => (F x-z)⁻¹) (fun x hx => ((h x hx).sub analyticAt_const).inv
    (sub_ne_zero.mpr fun e => hz ((show F x = z from e) ▸ d hx)))

end ANNS.ChapterIII.Kazama.Suspension

