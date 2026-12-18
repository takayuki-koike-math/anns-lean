module

public import Oka.DimensionVanishingIntersection

/-! Excision of just one part of a relatively clopen decomposition of a closed set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} R} {U V W T : Opens X} {K L E F : Set X} {n k : ℕ}
variable (J : InjectiveResolution M)

theorem exact_left (hu : ExactOn J (U ⊔ V) n) (hi : ExactOn J (U ⊓ V) n) :
    ExactOn J U n := by
  intro x hx
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  obtain ⟨z,hz⟩ := hi (rst _ i x) (by rw [action_res,hx,rst_zero])
  obtain ⟨a₀,ha⟩ := module_surj (term J n) i z
  let a : Sec (term J n) U := a₀
  change rst _ i a = z at ha
  let b := x - action (d J n) U a
  have he : rst _ i b = rst (term J (n+1)) j 0 := by
    unfold b rst res
    rw [map_sub]
    change rst _ i x - rst _ i (action _ _ _) = rst _ j 0
    rw [← action_res,ha,hz,sub_self,rst_zero]
  obtain ⟨y,hy,hy'⟩ := glue_two (under (term J (n+1))) b 0 he
  change rst (term J (n+1)) le_sup_left y = b at hy
  change rst (term J (n+1)) le_sup_right y = 0 at hy'
  have hh : action (d J (n+1)) _ y = 0 := by
    refine eq_two (under (term J (n+2))) _ _ ?_ ?_
    · change rst _ le_sup_left (action _ _ _) = rst _ (le_sup_left (b := V)) 0
      rw [← action_res,hy,rst_zero]
      unfold b
      rw [map_sub,hx,action_null (J.cocomplex.d_comp_d n (n+1) (n+2)),sub_zero]
    · change rst _ le_sup_right (action _ _ _) = rst _ (le_sup_right (a := U)) 0
      rw [← action_res,hy',map_zero,rst_zero]
  obtain ⟨c,hc⟩ := hu y hh
  refine ⟨rst _ le_sup_left c + a,?_⟩
  rw [map_add,action_res,hc,hy,sub_add_cancel]

def Above (U : Opens X) (k : ℕ) : Prop := ∀ n, k ≤ n+1 → ExactOn J U n

theorem acyclic_above (h : Acyclic M U) (k : ℕ) : Above J U k :=
  fun n _ => exactOn J n (h _ (by omega))

theorem part (hu : Above J (U ⊔ V) k) (hi : Above J (U ⊓ V) k) : Above J U k :=
  fun n hn => exact_left J (hu n hn) (hi n hn)
end Oka.Grauert.DimensionVanishing
