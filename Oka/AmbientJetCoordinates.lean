module

public import Oka.AmbientJetLeibniz

/-! Constant germs, arbitrary tangential germs, and the extra linear coordinates realize the elementary first jets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AmbientJet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm AnalyticChart RegularSequence
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {y : Y}
variable {Z : Set V} {u : Y → V} {v : V → Y} {I : Type} [Fintype I]

variable (m : Param B Z u v y)

theorem constant (b : Atlas B) (w : ℂ) :
    restriction m I (scalar (atlas _) (pt (origin I (u y))) w) = scalar b y w := by
  rw [← germ_const]
  exact (along_rep m analyticAt_const).unique (rep_const b w)

theorem normal_constant (w : ℂ) (i : I) :
    normal m i (scalar (atlas _) (pt (origin I (u y))) w) = 0 := by
  rw [← germ_const]
  exact partial_constant m w i

theorem evaluate (r : base (origin I (u y))) :
    StalkRing.eval (unthick B) y (restriction m I r) =
      StalkRing.eval (unthick (whole _)) (pt (origin I (u y))) r := by
  obtain ⟨f,h,rfl⟩ := has_rep r
  exact (along_rep m h).eval.trans (represents_germ h).eval.symm

theorem pure (I : Type) [Fintype I] (r : baseStalk B y) :
    ∃ a : base (origin I (u y)), restriction m I a = r ∧ ∀ i, normal m i a = 0 := by
  obtain ⟨f,h⟩ := represents (A := B) r
  obtain ⟨g,hg,e⟩ := (m.represent f).mp h.hol
  have a : AnalyticAt ℂ (g ∘ Prod.fst) (origin I (u y)) := hg.comp_of_eq (analyticAt_fst (p := origin I (u y))) rfl
  refine ⟨_,(along_rep m a).unique (h.congr e),fun i => ?_⟩
  apply (partial_rep m a i).unique
  apply (rep_zero (A := B) (x := y)).congr
  filter_upwards [m.cont.eventually hg.eventually_analyticAt] with z hz
  let l := ContinuousLinearMap.fst ℂ V (I → ℂ)
  change (0 : ℂ) = fderiv ℂ (g ∘ l) (origin I (u z)) (vertical V i)
  rw [fderiv_comp (f := ⇑l) (origin I (u z)) hz.differentiableAt l.differentiableAt,l.fderiv]
  exact (map_zero (fderiv ℂ g (u z))).symm

theorem axis (i : I) :
    ∃ a : base (origin I (u y)), restriction m I a = 0 ∧
      ∀ j, normal m j a = if j = i then 1 else 0 := by
  let l : (V × (I → ℂ)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ V (I → ℂ))
  have h := l.analyticAt (origin I (u y))
  refine ⟨_,(along_rep m h).unique rep_zero,fun j => ?_⟩
  apply (partial_rep m h j).unique
  have e : (partialAlong j l ∘ u) = fun _ => if j = i then 1 else (0 : ℂ) := by
    funext z
    simp only [partialAlong,Function.comp_apply,l.fderiv]
    change (Pi.single j (1 : ℂ) : I → ℂ) i = _
    simp [Pi.single_apply,eq_comm]
  rw [e]
  split <;> first | exact rep_zero | exact rep_one
end Oka.Grauert.AmbientJet
