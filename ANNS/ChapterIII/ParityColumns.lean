module

public import ANNS.ChapterIII.NaturalHodgeSymbols
public import ANNS.ChapterIII.PairDifferential
public import ANNS.ChapterIII.ChernHolomorphicDifferential

/-! # ANNS III.2.105. Parity on all columns via the square of the complex-linear star -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


open Matrix

theorem column_induction (R : Column U r → Prop)
    (ht : ∀ {p q} (u : Column U r), TypedColumn p q u → R u)
    (ha : ∀ v w, R v → R w → R (v+w)) (u : Column U r) : R u := by
  let t (S : Idx n) (i : Fin r) : Local U :=
    Bidegree.component ((exteriorBasis n).coord S) (u i) ⊗ₜ[ℂ] (exteriorBasis n) S
  have he : ∑ S, t S = u := by
    funext i
    rw [Finset.sum_apply]
    exact component_expansion (u i)
  rw [← he]
  apply Finset.sum_induction _ _ ha (ht (p := 0) (q := 0) 0 (fun _ ↦ Submodule.zero_mem _))
  intro S _
  obtain ⟨p,q,J,K,rfl⟩ := exterior_decode S
  apply ht (p := p) (q := q)
  intro i
  unfold t
  rw [← monomial_basis]
  exact pure_mem _ _ _

variable (g : BaseMetric U)

def signC (g : BaseMetric U) (r : ℕ) : Module.End ℂ (Column U r) :=
  (Natural.star.column g r).comp (Natural.star.column g r)

theorem sign_type {u : Column U r} (hu : TypedColumn p q u) :
    signC g r u = (-1:ℂ)^(p+q) • u :=
  funext fun i ↦ operator_square g (hu i)

theorem hol_sign {Γ : Square U r} (hΓ : Typed 1 0 Γ) (u : Column U r) :
    holOp Γ (signC g r u) = -signC g r (holOp Γ u) := by
  induction u using column_induction with
  | @ht p q u hu =>
    rw [sign_type g hu,map_smul,sign_type g (holOp_degree hΓ hu),
      show p+1+q=p+q+1 by omega,pow_succ,mul_neg_one]
    apply neg_eq_iff_eq_neg.mp
    exact (_root_.neg_smul _ _).symm
  | ha v w hv hw =>
    rw [map_add,map_add,map_add,map_add,hv,hw,neg_add]

theorem anti_sign (u : Column U r) :
    WithFrame.component U r .anti (signC g r u) =
      -signC g r (WithFrame.component U r .anti u) := by
  induction u using column_induction with
  | @ht p q u hu =>
    have he : TypedColumn p (q+1) (WithFrame.component U r .anti u) :=
      fun i ↦ anti_shift _ (hu i)
    rw [sign_type g hu,map_smul,sign_type g he,← Nat.add_assoc,pow_succ,
      mul_neg_one]
    apply neg_eq_iff_eq_neg.mp
    exact (_root_.neg_smul _ _).symm
  | ha v w hv hw =>
    rw [map_add,map_add,map_add,map_add,hv,hw,neg_add]

end ANNS.ChapterIII.Bidegree.FiberHodge
