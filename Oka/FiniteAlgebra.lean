module

public import Oka.Parametrization
public import Oka.Primitive

/-! The finite injective homomorphism of local rings associated to a dominant projection. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}
open HolGerm Weak

def baseChange (π : V → B) {a : V} (ha : π a = 0) (hp : AnalyticAt ℂ π a) :
    HolGerm B →+* HolGerm V where
  toFun u := germAt (u.representative ∘ π) a (u.representative_analytic.comp_of_eq hp ha)
  map_zero' := by
    apply germAt_congr _ (show AnalyticAt ℂ (fun _ => (0 : ℂ)) a from analyticAt_const)
    have ht := hp.continuousAt.tendsto
    rw [ha] at ht
    exact ht.eventually (Germ.coe_eq.mp (representative_germ (0 : HolGerm B)))
  map_one' := by
    apply germAt_congr _ (show AnalyticAt ℂ (fun _ => (1 : ℂ)) a from analyticAt_const)
    have ht := hp.continuousAt.tendsto
    rw [ha] at ht
    exact ht.eventually (Germ.coe_eq.mp (representative_germ (1 : HolGerm B)))
  map_add' u v := by
    have ht := hp.continuousAt.tendsto
    rw [ha] at ht
    have he : (u+v).representative =ᶠ[𝓝 (0 : B)] u.representative + v.representative := by
      apply Germ.coe_eq.mp
      rw [representative_germ,Germ.coe_add,representative_germ,representative_germ]
      rfl
    exact germAt_congr _ ((u.representative_analytic.comp_of_eq hp ha).add
      (v.representative_analytic.comp_of_eq hp ha)) (ht.eventually he)
  map_mul' u v := by
    have ht := hp.continuousAt.tendsto
    rw [ha] at ht
    have he : (u*v).representative =ᶠ[𝓝 (0 : B)] u.representative * v.representative := by
      apply Germ.coe_eq.mp
      rw [representative_germ,Germ.coe_mul,representative_germ,representative_germ]
      rfl
    exact germAt_congr _ ((u.representative_analytic.comp_of_eq hp ha).mul
      (v.representative_analytic.comp_of_eq hp ha)) (ht.eventually he)

def Dominant.induced (h : Dominant π Z a) : HolGerm B →+* LocalRing Z a :=
  (residue Z a).comp (baseChange π h.center h.hol)

theorem Dominant.rep (h : Dominant π Z a) (u : HolGerm B) :
    h.induced u = residue Z a (germAt (u.representative ∘ π) a
      (u.representative_analytic.comp_of_eq h.hol h.center)) := rfl

theorem Dominant.induced_fun (h : Dominant π Z a) {b : B → ℂ} (hb : AnalyticAt ℂ b 0) :
    h.induced (ofFun b hb) = residue Z a (germAt (b ∘ π) a (hb.comp_of_eq h.hol h.center)) := by
  have ht := h.hol.continuousAt.tendsto
  rw [h.center] at ht
  rw [h.rep]
  exact congrArg (residue Z a) (germAt_congr _ _ (ht.eventually
    (Germ.coe_eq.mp (representative_germ (ofFun b hb)))))

theorem Dominant.injective (h : Dominant π Z a) : Function.Injective h.induced := by
  intro u v he
  rw [h.rep,h.rep,residue_eq] at he
  apply Subtype.ext
  rw [← u.representative_germ,← v.representative_germ]
  apply Germ.coe_eq.mpr
  filter_upwards [h.onto,h.small he] with x hx he'
  obtain ⟨z,hz,rfl⟩ := hx
  exact he' z ⟨hz,rfl⟩ hz

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem Dominant.module_finite (h : Dominant π Z a) :
    letI := h.induced.toAlgebra
    Module.Finite (HolGerm B) (LocalRing Z a) := by
  let := h.induced.toAlgebra
  obtain ⟨m,G,hG,hgen⟩ := local_sections h.small h.center h.space h.hol
  apply finite_sum_span (R := HolGerm B) (fun i => residue Z a (germAt (G i) a (hG i)))
  intro u
  obtain ⟨g,hg,rfl⟩ := residue_surj u
  have he (z) (hz : z ∈ Points π Z 0) : z = a := by
    by_contra hn
    exact (h.small (F := fun w => w ≠ z)
      (continuousAt_id.eventually_ne (Ne.symm hn))).self_of_nhds z hz rfl
  obtain ⟨c,hc,hce⟩ := hgen.self_of_nhds g (by
    intro z hz
    rw [he z hz]
    exact ⟨g,hg,Eventually.of_forall fun _ _ => rfl⟩)
  let F := fun i z => c i (π z) * G i z
  have hF (i) : AnalyticAt ℂ (F i) a := ((hc i).comp_of_eq h.hol h.center).mul (hG i)
  have hs : AnalyticAt ℂ (fun z => ∑ i, F i z) a := analytic_sum _ _ (fun i _ => hF i)
  refine ⟨fun i => ofFun (c i) (hc i),?_⟩
  have e := (residue_eq (Z := Z) hg hs).mpr (hce a ⟨h.point,h.center⟩)
  rw [e,germAt_sum F a hF hs,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,RingHom.algebraMap_toAlgebra,h.induced_fun,← map_mul]
  rfl

end Oka.Third
