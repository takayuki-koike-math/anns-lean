module

public import ANNS.ChapterIII.TensorBidegree
public import ANNS.ChapterIII.BidegreeProjector
public import ANNS.ChapterIII.TransposeDolbeault

/-! # ANNS III.2.132. Detection of distributional forms on complementary tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 255000
open Set Function Filter Topology Bornology ComplexTangent
open Bidegree Positivity TensorProduct
open OneOne
open scoped TensorProduct ContDiff ComplexConjugate Classical
variable {n p q k l r : ℕ} {Ω : Opens (H n)}

abbrev Tests (Ω : Opens (H n)) := Bidegree.Field (Test Ω) n
abbrev Currents (Ω : Opens (H n)) := Bidegree.Field (Current Ω) n

theorem action_bidimension (hp : p+k = n) (hq : q+l = n)
    {S : Currents Ω} (s : S ∈ forms (Current Ω) n p q) :
    Bidegree.Frame.Bidimension k l (action Ω S) := by
  intro i j ne η hη
  refine form_induction (fun w => action Ω S w = 0) ?_ (map_zero _) ?_ ?_ hη
  · intro φ A B
    refine form_induction (fun v => action Ω v (φ ⊗ₜ[ℂ] monomial A B) = 0)
      ?_ ?_ ?_ ?_ s
    · intro T C D
      have e : (n,n) ≠ (p+i,q+j) := by
        intro h
        obtain ⟨a,b⟩ := Prod.mk.inj h
        exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rw [action_basic,density_zero (Bidegree.Frame.monomial_mul C D A B) e,zero_mul]
    · rw [map_zero,LinearMap.zero_apply]
    · intro x y a b
      rw [map_add,LinearMap.add_apply,a,b,zero_add]
    · intro c x a
      rw [map_smul,LinearMap.smul_apply,a,smul_zero]
  · intro x y a b
    rw [map_add,a,b,zero_add]
  · intro c x a
    rw [map_smul,a,smul_zero]

theorem homogeneous_ext (hp : p+k = n) (hq : q+l = n)
    {S T : Currents Ω} (s : S ∈ forms (Current Ω) n p q)
    (t : T ∈ forms (Current Ω) n p q)
    (h : ∀ η ∈ forms (Test Ω) n k l, action Ω S η = action Ω T η) : S = T := by
  have e : action Ω S = action Ω T := by
    apply LinearMap.ext
    intro w
    rw [← component_expansion w,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨u,v,A,B,rfl⟩ := exterior_decode i
    rw [← monomial_basis]
    by_cases a : (k,l) = (u,v)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact h _ (pure_mem _ _ _)
    exact (action_bidimension hp hq s a _ (pure_mem _ _ _)).trans
      (action_bidimension hp hq t a _ (pure_mem _ _ _)).symm
  exact action_ext fun φ a => DFunLike.congr_fun e _

end ANNS.ChapterIII.SupportDuality

