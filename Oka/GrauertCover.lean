module

public import Oka.ModuleDimensionShift

/-! Mayer–Vietoris for a finite acyclic cover, in sections of an arbitrary
injective resolution of a module. The bound depends on the number of opens,
not the cardinality of any fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Cartan
open Stein SiteSections
variable (J₀ : InjectiveResolution M) {n : ℕ}


namespace Resolution

/-- Kill the difference on the intersection before gluing the primitives. -/
theorem exact_union (hU : ExactOn J₀ U (n+1)) (hV : ExactOn J₀ V (n+1))
    (hUV : ExactOn J₀ (U ⊓ V) n) : ExactOn J₀ (U ⊔ V) (n+1) := by
  intro x hx
  obtain ⟨a,ha⟩ := hU (rst _ le_sup_left x) (by rw [action_res,hx,rst_zero])
  obtain ⟨b,hb⟩ := hV (rst _ le_sup_right x) (by rw [action_res,hx,rst_zero])
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  obtain ⟨c,hc⟩ := hUV (rst _ i a - rst _ j b) (by
    rw [map_sub,action_res,action_res,ha,hb,rst_rst,rst_rst,sub_self])
  obtain ⟨z,hz⟩ := module_surj (term J₀ n) i c
  change rst (term J₀ n) i z = c at hz
  let a' := a - action (d J₀ n) U z
  have h' : rst _ i a' = rst _ j b := by
    change rst _ i (a - _) = _
    unfold rst res
    rw [map_sub]
    change rst _ i a - rst _ i (action (d J₀ n) U z) = _
    rw [← action_res,hz,hc,sub_sub_cancel]
  obtain ⟨y,hy,hy'⟩ := glue_two (under (term J₀ (n+1))) a' b h'
  change rst (term J₀ (n+1)) le_sup_left y = a' at hy
  change rst (term J₀ (n+1)) le_sup_right y = b at hy'
  refine ⟨y,eq_two (under (term J₀ (n+2))) _ _ ?_ ?_⟩
  · change rst _ le_sup_left (action _ _ _) = rst _ (le_sup_left (b := V)) x
    rw [← action_res,hy]
    unfold a'
    rw [map_sub,action_null (J₀.cocomplex.d_comp_d n (n+1) (n+2)),sub_zero,ha]
  · change rst _ le_sup_right (action _ _ _) = rst _ (le_sup_right (a := U)) x
    rw [← action_res,hy',hb]

theorem exact_empty (n : ℕ) : ExactOn J₀ ⊥ n :=
  fun _ _ => ⟨0,empty_eq _ (fun _ h => h) _ _⟩

end Resolution

def Intersections (P : Opens Y → Prop) (Ω : I → Opens Y) (s : Finset I) (U : Opens Y) : Prop :=
  ∀ t : Finset I, t ⊆ s → t.Nonempty → P (U ⊓ t.inf Ω)

open Resolution

theorem exact_cover (Ω : I → Opens Y) (s : Finset I)
    (ha : Intersections (Acyclic M) Ω s U) (hn : s.card ≤ n+1) :
    ExactOn J₀ (U ⊓ s.sup Ω) n := by
  induction s using Finset.induction_on generalizing U n with
  | empty =>
    rw [Finset.sup_empty,inf_bot_eq]
    exact exact_empty _ _
  | @insert a s hs ih =>
    rw [Finset.card_insert_of_notMem hs] at hn
    have h : Acyclic M (U ⊓ Ω a) := by
      simpa using ha {a} (by simp) (by simp)
    rw [Finset.sup_insert,inf_sup_left]
    cases n with
    | zero =>
      have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [he,Finset.sup_empty,inf_bot_eq,sup_bot_eq]
      exact exactOn J₀ 0 (h 1 (by decide))
    | succ n =>
      apply exact_union _ (exactOn J₀ _ (h _ (by omega)))
      · exact ih (fun t ht => ha _ (ht.trans (Finset.subset_insert _ _))) (by omega)
      · rw [← inf_assoc,inf_right_comm U (Ω a) U,inf_idem]
        apply ih _ (by omega)
        intro t ht hne
        rw [inf_assoc,← Finset.inf_insert]
        exact ha _ (Finset.insert_subset_insert a ht) (Finset.insert_nonempty _ _)

theorem cover_vanish (Ω : I → Opens Y) (s : Finset I) (hu : U ≤ s.sup Ω)
    (ha : Intersections (Acyclic M) Ω s U) (hn : s.card ≤ n+1) :
    ExactOn J₀ U n := by
  simpa only [inf_eq_left.mpr hu] using exact_cover J₀ Ω s ha hn

end Oka.Grauert
