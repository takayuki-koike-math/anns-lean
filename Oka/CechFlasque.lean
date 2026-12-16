module

public import Oka.CechDifferential

/-! Row exactness for a finite cover and an injective module. We never need
extension of *holomorphic* sections across the boundary of an open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}


theorem same_rst (x : Sec M U) (i : V ≤ U) (j : W ≤ U) (e : V = W) :
    rst M i x = 0 ↔ rst M j x = 0 := by subst W; rfl

theorem restrict_zero (l : List I) (x : Sec M U) :
    δ (aug Ω l x) = 0 ↔ rst M (inf_le_left (b := l.toFinset.sup Ω)) x = 0 := by
  induction l with
  | nil =>
    rw [List.toFinset_nil,Finset.sup_empty,same_rst x _ bot_le (inf_bot_eq U)]
    exact iff_of_true (empty_ext _ _) (empty_eq _ (fun _ h => h) _ _)
  | cons a l ih =>
    let D := U ⊓ Ω a
    let E := U ⊓ l.toFinset.sup Ω
    let d : D ≤ U := inf_le_left
    let e : E ≤ U := inf_le_left
    rw [List.toFinset_cons,Finset.sup_insert,same_rst x _ (sup_le d e) (inf_sup_left U (Ω a) (l.toFinset.sup Ω))]
    constructor
    · intro h
      have h₁ : δ (aug Ω l x) = 0 := congrArg fst h
      have h₂ : rst M d x = 0 := congrFun (congrArg snd h) .nil
      apply Cartan.eq_two (under M) (U := D) (W := E)
      · change rst M _ (rst M _ x) = rst M _ 0
        rw [rst_rst,rst_zero]
        exact h₂
      · change rst M _ (rst M _ x) = rst M _ 0
        rw [rst_rst,rst_zero]
        exact ih.mp h₁
    · intro h
      apply pair_ext
      · change δ (aug Ω l x) = 0
        apply ih.mpr
        have hh := congrArg (rst M (le_sup_right (a := D) (b := E))) h
        rwa [rst_rst,rst_zero] at hh
      · apply at_zero
        change rst M d x = 0
        have hh := congrArg (rst M (le_sup_left (a := D) (b := E))) h
        rwa [rst_rst,rst_zero] at hh

theorem aug_inj (h : U ≤ l.toFinset.sup Ω) (x : Sec M U) (hx : δ (aug Ω l x) = 0) :
    x = 0 := by
  have e := congrArg (rst M (le_inf (le_refl U) h)) ((restrict_zero l x).mp hx)
  rwa [rst_rst,rst_zero,rst_id] at e

theorem patch [Injective M] (l : List I) (a : I) (x : Sec M U)
    (y : Sec M (U ⊓ Ω a))
    (he : δ (aug Ω l (rst M inf_le_left x)) = δ (aug Ω l y)) :
    ∃ z : Sec M U, δ (aug Ω l z) = δ (aug Ω l x) ∧ rst M inf_le_left z = y := by
  let D := U ⊓ Ω a
  let E := U ⊓ l.toFinset.sup Ω
  let d : D ≤ U := inf_le_left
  let e : E ≤ U := inf_le_left
  have h₀ : δ (aug Ω l (rst M d x - y)) = 0 := by
    rw [show aug Ω l (rst M d x - y) = aug Ω l (rst M d x) - aug Ω l y from at_zero _ _ rfl,
      δ_sub,he,sub_self]
  have h := (restrict_zero _ _).mp h₀
  have h' : rst M (inf_le_left (b := E)) y = rst M (inf_le_right (a := D)) (rst M e x) := by
    have h'' := congrArg (rst M (show D ⊓ E ≤ D ⊓ l.toFinset.sup Ω from
      le_inf inf_le_left (inf_le_right.trans inf_le_right))) h
    rw [rst_rst,rst_zero] at h''
    have sub (W : Opens X) (i : W ≤ D) :
        rst M i (rst M d x - y) = rst M i (rst M d x) - rst M i y := map_sub _ _ _
    rw [sub,rst_rst,sub_eq_zero] at h''
    rw [rst_rst]
    exact h''.symm
  obtain ⟨t,ht,ht'⟩ := Cartan.glue_two (under M) y (rst M e x) h'
  let j := sup_le d e
  obtain ⟨z,hz⟩ := module_surj M j t
  change Sec M U at z
  change rst M j z = t at hz
  change rst M le_sup_left t = y at ht
  change rst M le_sup_right t = rst M e x at ht'
  refine ⟨z,?_,by rw [← rst_rst _ le_sup_left j,hz,ht]⟩
  rw [← sub_eq_zero,← δ_sub,show aug Ω l z - aug Ω l x = aug Ω l (z-x) from at_zero _ _ rfl,
    restrict_zero]
  change rst M e (z-x) = 0
  rw [show rst M e (z-x) = rst M e z - rst M e x from map_sub _ _ _,
    ← rst_rst M le_sup_right j z,hz,ht',sub_self]

theorem row_exact [Injective M] (x : Co M Ω U l (n+1)) (hx : δ x = 0) :
    ∃ y : Co M Ω U l n, δ y = x := by
  induction l generalizing U n with
  | nil => exact ⟨0,empty_ext _ _⟩
  | cons a l ih =>
    have h₁ : δ (fst x) = 0 := congrArg fst hx
    have h₂ : res le_rfl inf_le_left (fst x) = δ (snd x) :=
      sub_eq_zero.mp (congrArg snd hx)
    obtain ⟨y,hy⟩ := ih _ h₁
    cases n with
    | zero =>
      let s := y .nil
      let t := snd x .nil
      have e : δ (aug Ω l (rst M inf_le_left s)) = δ (aug Ω l t) := by
        rw [show aug Ω l (rst M inf_le_left s) = res le_rfl (inf_le_left (b := Ω a)) y from
          at_zero _ _ rfl,δ_res,hy,h₂]
        exact congrArg δ (at_zero _ _ rfl)
      obtain ⟨z,hz,hz'⟩ := patch l a s t e
      refine ⟨aug Ω (a::l) z,pair_ext ?_ (at_zero _ _ hz')⟩
      exact hz.trans ((congrArg δ (at_zero (aug Ω l s) y rfl)).trans hy)
    | succ n =>
      let z := res le_rfl (inf_le_left (b := Ω a)) y - snd x
      have hz : δ z = 0 := by rw [show z = _ from rfl,δ_sub,δ_res,hy,h₂,sub_self]
      obtain ⟨t,ht⟩ := ih _ hz
      refine ⟨join y t,pair_ext hy ?_⟩
      rw [snd_δ,fst_join,snd_join,ht]
      exact sub_sub_cancel _ _

end Oka.Grauert.Cech
