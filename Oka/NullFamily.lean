module

public import Oka.NullEvaluation
public import Oka.RootControl

/-! Polynomial evaluation in the field of a family, before it is known that the last coordinates tend to the origin. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm Second
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {ι : Type} {U : Ultrafilter ι} {x : ι → V}

variable (hx : Tendsto x (U : Filter ι) (𝓝 0)) (y : ι → ℂ)
variable (P : (HolGerm V)[X])

theorem model_eval :
    P.eval₂ (atFamily hx) (Germ.coeRingHom (U : Filter ι) y) =
      Germ.coeRingHom (U : Filter ι) (fun i => (model 0 P (x i)).eval (y i)) := by
  let a := Germ.coeRingHom (U : Filter ι) (R := ℂ)
  let z (j : ℕ) (i : ι) := (P.coeff j).representative (x i) * y i ^ j
  have h : (fun i => (model 0 P (x i)).eval (y i)) =
      ∑ j ∈ Finset.range (P.natDegree+1), z j := by
    funext i
    simp only [model,Prod.fst_zero,Prod.snd_zero,sub_zero,eval_comp,eval_sub,eval_X,eval_C,
      coefficientPolynomial_eval_sum,Finset.sum_apply,z,coefficientFunction]
  rw [eval₂_eq_sum_range,h,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [at_rep]
  exact ((map_mul a ((P.coeff j).representative ∘ x) (y ^ j)).trans
    (congrArg (a ((P.coeff j).representative ∘ x) * ·) (map_pow a y j))).symm

theorem pair_tendsto (hm : P.Monic) (hc : P.map value = X ^ P.natDegree)
    (h : P.eval₂ (atFamily hx) (Germ.coeRingHom (U : Filter ι) y) = 0) :
    Tendsto (fun i => (x i,y i)) (U : Filter ι) (𝓝 0) := by
  rw [model_eval,coe_zero] at h
  apply tendsto_def.mpr
  intro s hs
  have e := roots_near (0 : V × ℂ) P hm hc (F := fun z => z ∈ s) hs
  exact ((hx.eventually e).and h).mono (fun i hi => hi.1 (y i) hi.2)

theorem pair_poly (t : Tendsto (fun i => (x i,y i)) (U : Filter ι) (𝓝 0)) :
    atFamily t (polynomial P) = P.eval₂ (atFamily hx) (Germ.coeRingHom (U : Filter ι) y) := by
  rw [model_eval,← model_germ 0 P,germAt_zero_center]
  rfl
end Oka.Nullstellensatz
