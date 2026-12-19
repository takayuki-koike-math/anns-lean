module

public import ANNS.ChapterIII.InverseStarColumns
public import ANNS.ChapterIII.StarLefschetzExchange

/-! # ANNS III.2.106. Conjugating a lowering commutator to the corresponding raising commutator -/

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


theorem sign_twice (g : BaseMetric U) (u : Column U r) : signC g r (signC g r u) = u := by
  induction u using column_induction with
  | ht u hu =>
    rw [sign_type g hu,map_smul,sign_type g hu,smul_smul,← mul_pow]
    simp
  | ha u v hu hv => rw [map_add,map_add,hu,hv]

/-- The dual commutator uses the parity sign from conjugating an odd operator twice. -/
theorem dual_bracket {E : Type} [AddCommGroup E] [Module ℂ E]
    (S L B D : Module.End ℂ E) (z : ℂ) (hu : ∀ u, S (L u) = B (S u))
    (hd : ∀ u, S (B u) = L (S u)) (ho : ∀ u, S (S (D (S (S u)))) = -D u)
    (he : B * D - D * B = z • (S.comp (D.comp S))) :
    S.comp (D.comp S) * L - L * S.comp (D.comp S) = z • D := by
  apply LinearMap.ext
  intro u
  have hp : B (D (S u)) - D (B (S u)) = z • S (D (S (S u))) :=
    DFunLike.congr_fun he (S u)
  change S (D (S (L u))) - L (S (D (S u))) = z • D u
  rw [hu,← hd,← map_sub,← neg_sub (B (D (S u))) _,hp,map_neg,map_smul,ho,smul_neg,neg_neg]

end ANNS.ChapterIII.Bidegree.FiberHodge
