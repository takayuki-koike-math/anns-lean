module

public import Oka.CutProducts
public import Oka.CompactAction

/-! Fréchet structure over the functions of the base, with compact-open action and real scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y} {sm : Montel.Smooth A}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {E F : Type} [AddCommGroup E] [AddCommGroup F]
variable [Module (Coeff A.R V) E] [Module (Coeff A.R V) F]


def scalarHom (sm : Montel.Smooth A) (V : Opens Y) : ℝ →+* Coeff A.R V where
  toFun := Compact.scalar sm V
  map_zero' := A.ext fun x => by simp
  map_one' := A.ext fun x => by simp
  map_add' a b := A.ext fun x => by simp
  map_mul' a b := A.ext fun x => by simp

structure Profile (sm : Montel.Smooth A) (V : Opens Y)
    (E : Type) [AddCommGroup E] [Module (Coeff A.R V) E] where
  S : Space E
  real :
    let _ := S.real
    ∀ (r : ℝ) (x : E), r • x = Compact.scalar sm V r • x
  act :
    let _ := S.metric
    ContinuousConstSMul (Coeff A.R V) E
  probes :
    let _ := S.metric
    Probes E
  action :
    let _ := S.metric
    Montel.Action (W := V) sm probes

section
variable [TopologicalSpace E] [TopologicalSpace F]

def paired (P : Probes E) (Q : Probes F) : Probes (E × F) := by
  let T : P.ι ⊕ Q.ι → Type := Sum.elim P.T Q.T
  let n : ∀ i, NormedAddCommGroup (T i)
    | .inl i => P.ng i
    | .inr i => Q.ng i
  let c : ∀ i, CompleteSpace (T i)
    | .inl i => P.complete i
    | .inr i => Q.complete i
  let j : E × F →+ ∀ i, T i := {
    toFun := fun x => Sum.rec (P.j x.1) (Q.j x.2)
    map_zero' := funext fun i => by cases i <;> simp
    map_add' := fun x y => funext fun i => by cases i <;> simp }
  exact ⟨_,T,n,c,j,(Homeomorph.sumPiEquivProdPi _ _ T).symm.isClosedEmbedding.comp
    (P.emb.prodMap Q.emb)⟩

def many (P : Probes E) (I : Type) : Probes (I → E) := by
  let T (i : I × P.ι) := P.T i.2
  let j : (I → E) →+ ∀ i, T i := {
    toFun := fun x i => P.j (x i.1) i.2
    map_zero' := funext fun i => by simp
    map_add' := fun x y => funext fun i => by simp }
  let e : (I → ∀ i, P.T i) ≃ₜ (∀ i, T i) := {
    toFun := fun x i => x i.1 i.2
    invFun := fun x a b => x (a,b)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_pi fun i => (continuous_apply _).comp (continuous_apply _)
    continuous_invFun := continuous_pi fun i => continuous_pi fun k => continuous_apply _ }
  exact ⟨_,T,(fun i => P.ng i.2),(fun i => P.complete i.2),j,
    e.isClosedEmbedding.comp (Topology.IsClosedEmbedding.piMap (fun _ => P.emb))⟩

end

namespace Profile
variable (P : Profile sm V E) (Q : Profile sm V F)

def prod (P : Profile sm V E) (Q : Profile sm V F) : Profile sm V (E × F) where
  S := P.S.prod Q.S
  real r x := Prod.ext (P.real r _) (Q.real r _)
  act := by
    let _ := P.S.metric
    let _ := Q.S.metric
    let _ := P.act
    let _ := Q.act
    exact inferInstanceAs (ContinuousConstSMul (Coeff A.R V) (E × F))
  probes := by
    let _ := P.S.metric
    let _ := Q.S.metric
    exact paired P.probes Q.probes
  action := by
    let _ := P.S.metric
    let _ := Q.S.metric
    constructor
    · rintro (i|i) r x hr
      · exact P.action.scalar _ _ _ hr
      · exact Q.action.scalar _ _ _ hr
    · intro a x z ha hx
      exact (P.action.joint a (fun n => (x n).1) z.1 ha ((continuous_fst.tendsto z).comp hx)).prodMk_nhds
        (Q.action.joint a (fun n => (x n).2) z.2 ha ((continuous_snd.tendsto z).comp hx))

def pi (P : Profile sm V E) (I : Type) [Fintype I] : Profile sm V (I → E) where
  S := P.S.pi I
  real r x := funext fun i => P.real r (x i)
  act := by
    let _ := P.S.metric
    let _ := P.act
    exact inferInstanceAs (ContinuousConstSMul (Coeff A.R V) (I → E))
  probes := by
    let _ := P.S.metric
    exact many P.probes I
  action := by
    let _ := P.S.metric
    constructor
    · intro i r x hr
      exact P.action.scalar i.2 r (x i.1) hr
    · intro a x z ha hx
      exact tendsto_pi_nhds.mpr fun i =>
        P.action.joint a (fun n => x n i) (z i) ha (((continuous_apply i).tendsto z).comp hx)

end Profile

end Oka.Grauert.Cut
