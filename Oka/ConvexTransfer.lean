module

public import Oka.ConvexWindow

/-! The open mapping theorem transfers norm control between windows on different Stein quotients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

namespace Window
variable (P Q : Window A) (i : P.inner ≤ Q.inner)
def pairs : Submodule ℂ (Q.Hinf × P.Hinf) where
  carrier := {d | ∀ x : P.inner, d.1.val (Q.z ⟨x,i x.property⟩) = d.2.val (P.z x)}
  add_mem' := by intro a b ha hb x; exact congrArg₂ (· + ·) (ha x) (hb x)
  zero_mem' := fun _ => rfl
  smul_mem' := by intro c a ha x; exact congrArg (c • ·) (ha x)

theorem pairs_closed : IsClosed (P.pairs Q i : Set (Q.Hinf × P.Hinf)) := by
  change IsClosed {d : Q.Hinf × P.Hinf | ∀ x : P.inner,
    d.1.val (Q.z ⟨x,i x.property⟩) = d.2.val (P.z x)}
  rw [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq
    ((BoundedHolomorphic.cont_eval _).comp continuous_fst)
    ((BoundedHolomorphic.cont_eval _).comp continuous_snd)

def project : (P.pairs Q i) →L[ℂ] Q.Hinf :=
  (ContinuousLinearMap.fst ℂ Q.Hinf P.Hinf).comp (P.pairs Q i).subtypeL

theorem project_onto (j : P.outer ≤ Q.inner) :
    Function.Surjective (P.project Q i) := by
  intro g
  obtain ⟨f,hf,he⟩ := P.rep _ ((Q.calculus g.function g.analytic).mono j)
  obtain ⟨b,hb⟩ := (P.compact.image_of_continuousOn
    (hf.mono P.room).continuousOn.norm).bddAbove
  let t := BoundedHolomorphic.ofFun f (hf.mono (P.small.trans P.room)) b
    (fun z hz => hb ⟨z,P.small hz,rfl⟩)
  refine ⟨⟨(g,t),?_⟩,rfl⟩
  intro x
  apply (BoundedHolomorphic.function_apply g (Q.z ⟨x,i x.property⟩)).symm.trans
  exact he _ (P.inc x.property)

theorem transfer (j : P.outer ≤ Q.inner) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : X → ℂ) (r : ℝ), 0 ≤ r → Q.Lift b r →
      P.Lift b (C*r) := by
  let l := P.inc.trans j
  let : CompleteSpace (P.pairs Q l) := (P.pairs_closed Q l).completeSpace_coe
  let π : (P.pairs Q l) →L[ℂ] Q.Hinf := P.project Q l
  have surj : Function.Surjective π := P.project_onto Q l j
  have hπ := ContinuousLinearMap.exists_preimage_norm_le (σ := RingHom.id ℂ) (E := ↥(P.pairs Q l))
    (F := Q.Hinf) π
  obtain ⟨C,hC,h⟩ := hπ surj
  refine ⟨C,hC,?_⟩
  rintro b r hr ⟨f,hf,hb,he⟩
  let g := BoundedHolomorphic.ofFun f hf r hb
  obtain ⟨⟨⟨u,v⟩,hu⟩,e,hv⟩ := h g
  change u = g at e
  subst u
  refine ⟨v.function,v.analytic,?_,?_⟩
  · intro z hz
    have ht : ‖v‖ ≤ ‖(g,v)‖ := le_max_right _ _
    exact (v.norm_apply_le ⟨z,hz⟩).trans (ht.trans (hv.trans (mul_le_mul_of_nonneg_left
      (BoundedHolomorphic.ofFun_norm_le _ _ _ hr hb) hC.le)))
  · intro x hx
    rw [he x (j (P.inc hx))]
    exact (hu ⟨x,hx⟩).trans (v.function_apply (P.z ⟨x,hx⟩)).symm

end Window
end Oka.Grauert.Convexity
