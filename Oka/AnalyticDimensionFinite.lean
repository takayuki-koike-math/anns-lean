module

public import Oka.AnalyticDimensionChart
public import Oka.FiniteFibres

/-! Finite holomorphic maps to arbitrary finite-dimensional bases bound the local dimension, without a dominance hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm Weak
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem finite_bound (k : Concentrated π Z 0 a) (e : π a = 0)
    (hZ : AnalyticSetAt Z a) (ha : a ∈ Z) (h : AnalyticAt ℂ π a) :
    dim Z a ≤ ringKrullDim (HolGerm B) := by
  let u := (Third.residue Z a).comp (Third.baseChange π e h)
  have l {b : B → ℂ} (hb : AnalyticAt ℂ b 0) :
      u (ofFun b hb) = Third.residue Z a (germAt (b ∘ π) a (hb.comp_of_eq h e)) := by
    have t := h.continuousAt.tendsto
    rw [e] at t
    exact congrArg (Third.residue Z a) (germAt_congr
      ((ofFun b hb).representative_analytic.comp_of_eq h e) _ (t.eventually
      (Germ.coe_eq.mp (representative_germ (ofFun b hb)))))
  let _ := u.toAlgebra
  have s : Module.Finite (HolGerm B) (Third.LocalRing Z a) := by
    obtain ⟨m,G,hG,hgen⟩ := local_sections k e hZ h
    apply finite_sum_span (R := HolGerm B) (fun i => Third.residue Z a (germAt (G i) a (hG i)))
    intro r
    obtain ⟨g,hg,rfl⟩ := residue_surj r
    obtain ⟨c,hc,hce⟩ := hgen.self_of_nhds g (by
      intro z hz
      have p : z = a := by
        by_contra hn
        exact (k (F := fun w => w ≠ z) (continuousAt_id.eventually_ne
          (Ne.symm hn))).self_of_nhds z hz rfl
      subst z
      exact ⟨g,hg,Eventually.of_forall fun _ _ => rfl⟩)
    let F := fun i z => c i (π z) * G i z
    have hF (i) : AnalyticAt ℂ (F i) a := ((hc i).comp_of_eq h e).mul (hG i)
    have hs : AnalyticAt ℂ (fun z => ∑ i, F i z) a := analytic_sum _ _ (fun i _ => hF i)
    refine ⟨fun i => ofFun (c i) (hc i),?_⟩
    rw [(residue_eq (Z := Z) hg hs).mpr (hce a ⟨ha,e⟩),germAt_sum F a hF hs,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def,RingHom.algebraMap_toAlgebra,l,← map_mul]
    rfl
  exact Order.krullDim_le_of_strictMono _ strict_comap

theorem finite_at_bound (k : FiniteAt π Z (π a)) (h : a ∈ Z) :
    dim Z a ≤ ringKrullDim (HolGerm B) := by
  obtain ⟨F⟩ := k.separation
  let q : Points π Z (π a) := ⟨a,h,rfl⟩
  have l : ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ Z ∩ F.U q :=
    Filter.Eventually.mono ((F.isOpen q).mem_nhds (F.mem q)) fun _ h =>
      ⟨fun v => ⟨v,h⟩,And.left⟩
  rw [dim_congr l]
  apply finite_bound (π := fun z => π z - π a) _ (sub_self _)
    (F.analytic q) ⟨h,F.mem q⟩ ((k.hol a q.property).sub analyticAt_const)
  intro P hP
  have t : Tendsto (fun b : B => b + π a) (𝓝 0) (𝓝 (π a)) := by
    simpa using (continuousAt_id (x := (0 : B))).add_const (π a) |>.tendsto
  filter_upwards [t.eventually (F.small q hP)] with b hb z hz
  exact hb z ⟨hz.1,(sub_eq_iff_eq_add.mp hz.2)⟩
end Oka.Grauert.AnalyticDimension
