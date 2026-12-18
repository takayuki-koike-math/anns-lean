module

public import Oka.AnalyticChartFirstOrder

/-! The normal derivative varies holomorphically and defines a section of the extended chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm AnalyticChart RegularSequence AmbientJet
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable {E : Thickening R A} {d : ℂ →+* Coeff R ⊤} {x : X}
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {b : Atlas B}
variable {j : X → Y} {a : ∀ t : X, baseStalk B (j t) →+* stalk R t}
variable {I : Type} [Fintype I] {n : I → ∀ t, stalk R t}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {Z : Set V} {u : Y → V} {v : V → Y}

namespace FirstOrder
variable (h : FirstOrder E d b j a n x)

theorem sections_map (l : Normalize.Model B Z u v (j x)) (w : Full (V × (I → ℂ)) → ℂ)
    (hw : Hol (whole _) (pt (origin I (u (j x)))) w) :
    SectionAt R x (fun t => h.maps Z u v t (value (whole _) (pt (origin I (u (j t)))) w)) := by
  let F := w ∘ pt
  have e : AnalyticAt ℂ F (origin I (u (j x))) := analytic_iff.mp hw
  have g := h.sections _ (l.atPoint.pull (analytic_along e))
  have r (i : I) := (h.sections _ (l.atPoint.pull (analytic_partial e i))).mul (h.regular i)
  apply (g.add (SectionAt.sum r Finset.univ)).congr
  have c := ((ContinuousLinearMap.inl ℂ V (I → ℂ)).continuous.tendsto _).comp
    (l.atPoint.cont.comp h.cont)
  filter_upwards [h.cont.eventually l,c.eventually e.eventually_analyticAt] with t k d'
  have z : AnalyticAt ℂ F (origin I (u (j t))) := d'
  change _ = h.maps Z u v t (AmbientJet.germAt (origin I (u (j t))) F)
  rw [h.formula k]
  have e₀ : value B (j t) (along F ∘ u) = restriction k I (AmbientJet.germAt (origin I (u (j t))) F) :=
    value_eq (along_rep k z)
  have e₁ (i : I) : value B (j t) (partialAlong i F ∘ u) = normal k i (AmbientJet.germAt (origin I (u (j t))) F) :=
    value_eq (partial_rep k z i)
  simp only [e₀,e₁]

include h in
theorem presentedAt : PresentedAt E d x := by
  obtain ⟨r,D,p,q,m⟩ := exists_model b (j x)
  refine ⟨_,_,_,AmbientJet.atlas ((Fin r → ℂ) × (I → ℂ)),
    fun t => pt (origin I (p (j t))),h.maps D p q,?_,h.onto m.atPoint,?_,?_,
    h.sections_map m⟩
  · have c : Continuous (pt : ((Fin r → ℂ) × (I → ℂ)) → Full _) := continuous_id.subtype_mk _
    have d : Continuous (origin I : (Fin r → ℂ) → _) :=
      (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (I → ℂ)).continuous
    exact (c.comp d).continuousAt.comp (m.atPoint.cont.comp h.cont)
  · filter_upwards [h.cont.eventually m,h.residue] with t k e
    exact h.value_map k e
  · filter_upwards [h.cont.eventually m,h.constants] with t k e
    exact h.scalar_map k e
end FirstOrder
end Oka.Grauert.AnalyticChart
