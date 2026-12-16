module

public import Oka.AmbientBanach
public import Oka.CartanFunctions
public import Oka.PieceScalars

/-! Uniform control when passing from one ambient space to another.
The open mapping theorem is applied to a closed space of pairs whose restrictions agree.
No continuous linear extension operator is assumed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Piece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable (P : Piece A) {Y Z : Opens P.D}


/-- Every scalar section lifts to the whole outer ambient polydisc. -/
theorem scalar_rep (c : Coeff A.R P.outer) :
    ∃ f : P.V → ℂ, AnalyticOnNhd ℂ f P.D ∧ ∀ x : P.outer, f (P.f x) = A.ev x c := by
  let d := ρ A.R (P.dom_le ⊤) c
  have hs : P.Zset ⊆ P.D := by rintro _ ⟨x,hx,rfl⟩; exact hx.2
  obtain ⟨f,hf,he⟩ := polydisc_extension_of_germs hs P.analytic
    (f := P.representative d) (by
      intro p hp
      obtain ⟨g,hg,e⟩ := P.rep_regular d (by rw [region_top]; exact hs hp)
      exact ⟨g,hg,e.mono (fun _ h hy => (h hy).symm)⟩)
  refine ⟨f,hf,fun x => ?_⟩
  exact (he ⟨x.val,x.property,rfl⟩).trans ((P.rep_eq d ⟨x.val,P.dom_top x.property⟩).trans
    (A.res _ _ c))

abbrev Hinf := BoundedHolomorphic P.G
def z (x : P.inner) : P.G := ⟨P.f x,x.property.2⟩

variable (Q : Piece A) (i : P.inner ≤ Q.inner)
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

theorem project_onto (H : IsStein A) (j : P.outer ≤ Q.inner) :
    Function.Surjective (P.project Q i) := by
  intro g
  obtain ⟨c,hc⟩ := H.calculus Q.s P.outer g.function (fun _ hx => g.analytic _ (j hx).2)
  obtain ⟨f,hf,he⟩ := P.scalar_rep c
  obtain ⟨b,hb⟩ := (P.brick.compact.image_of_continuousOn
    (hf.mono P.room').continuousOn.norm).bddAbove
  let t := BoundedHolomorphic.ofFun f (hf.mono (P.small.trans P.room')) b
    (fun z hz => hb ⟨z,P.small hz,rfl⟩)
  refine ⟨⟨(g,t),?_⟩,rfl⟩
  intro x
  apply (BoundedHolomorphic.function_apply g (Q.z ⟨x,i x.property⟩)).symm.trans
  exact (hc ⟨x.val,P.inner_le x.property⟩).symm.trans
    (he ⟨x.val,P.inner_le x.property⟩).symm

/-- Bounds refer to a representative on the ambient open polydisc.
This avoids taking limits in the subspace topology on a singular analytic set. -/
def Lift (b : Coeff A.R P.inner) (r : ℝ) : Prop :=
  ∃ f : P.V → ℂ, AnalyticOnNhd ℂ f P.G ∧ (∀ x ∈ P.G, ‖f x‖ ≤ r) ∧
    ∀ x : P.inner, A.ev x b = f (P.f x)

theorem transfer (H : IsStein A) (j : P.outer ≤ Q.inner) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Coeff A.R Q.inner) (r : ℝ), 0 ≤ r → Q.Lift b r →
      P.Lift (ρ A.R (P.inner_le.trans j) b) (C*r) := by
  let l := P.inner_le.trans j
  let : CompleteSpace (P.pairs Q l) := (P.pairs_closed Q l).completeSpace_coe
  let π : (P.pairs Q l) →L[ℂ] Q.Hinf := P.project Q l
  have surj : Function.Surjective π := P.project_onto Q l H j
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
  · intro x
    rw [A.res,he]
    exact (hu x).trans (v.function_apply (P.z x)).symm

end Oka.Stein.Piece
