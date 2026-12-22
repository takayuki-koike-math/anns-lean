module

public import ANNS.ChapterIII.RealAlternatingBasis

/-! # ANNS III.2.103. Expansion of an arbitrary scalar test, without a bidegree restriction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

def atBasis (g : Alt n d) (s : RealIndex n d) : ℂ :=
  g (paired n ∘ subtuple s)

def encode (g : Alt n d) : Alg n :=
  ∑ s : RealIndex n d,atBasis g s • realWord s

theorem realize_encode (g : Alt n d) : realize d (encode g) = g := by
  let b := pairedBasis n
  let L := exteriorPower.alternatingMapLinearEquiv g.toAlternatingMap
  apply ContinuousAlternatingMap.ext
  intro v
  have he := congrArg L ((b.exteriorPower d).sum_repr (exteriorPower.ιMulti ℝ d v))
  rw [map_sum] at he
  change _ = g.toAlternatingMap v
  unfold L at he
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at he
  rw [← he,realize_apply,encode,map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul,smul_eq_mul,word_coord,map_smul,Complex.real_smul,mul_comm,
    exteriorPower.basis_apply,exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem realize_surjective : Function.Surjective (realize (n := n) d) :=
  fun g ↦ ⟨encode g,realize_encode g⟩

theorem expansion (g : Alt n d) (v : Fin d → H n) :
    g v = ∑ s : RealIndex n d,atBasis g s * realize d (realWord s) v := by
  have ht := congrArg (fun f : Alt n d ↦ f v) (realize_encode g)
  change realize d (encode g) v = g v at ht
  rw [realize_apply,encode,map_sum] at ht
  simp only [map_smul,smul_eq_mul] at ht
  simp only [realize_apply]
  exact ht.symm

end ANNS.ChapterIII.Bidegree.Frame
