module

public import Oka.CechFlasque

/-! Columns from successive kernels of an injective resolution. On nonempty
index sets of a Leray cover the last projection is surjective on sections. -/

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
open Resolution
variable {J : InjectiveResolution M} {r q : ℕ}



theorem inj {b : M ⟶ N} (hb : Mono b) (U : Opens X) : Function.Injective (action b U) := by
  let F := SheafOfModules.toSheaf.{0} R
  have h : Mono (F.map b) := inferInstance
  have e : Mono ((F.map b).hom.app (op U)) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).mp e

theorem inc_lift (J : InjectiveResolution M) (n : ℕ) (x : Sec (term J n) U)
    (h : action (proj J n) U x = 0) :
    ∃ y : Sec (syz J n) U, action (inc J n) U y = x := by
  have hs := under_exact (Resolution.row_exact J n)
  let S := (row J n).map (SheafOfModules.toSheaf R)
  change ∃ y : Cartan.ASec S.X₁ U, Cartan.aa S.f U y = x
  exact TopCat.Sheaf.sections_exact_of_left_exact (X := TopCat.of X) (U := U) (S := S)
    hs.exact hs.mono_f (show Cartan.ASec S.X₂ U from x) h

theorem inc_of_cycle (J : InjectiveResolution M) (n : ℕ) (x : Sec (term J n) U)
    (h : action (d J n) U x = 0) :
    ∃ y : Sec (syz J n) U, action (inc J n) U y = x := by
  apply inc_lift J n
  apply inj (inc_mono J (n+1)) U
  rw [action_comp,proj_inc,h,map_zero]

theorem inc_inj (J : InjectiveResolution M) (n : ℕ) :
    Function.Injective (act (l := l) (U := U) (Ω := Ω) (n := q) (inc J n)) :=
  fun _ _ he => funext fun t => inj (inc_mono J n) _ (congrFun he t)

theorem exact_column (x : Co (term J n) Ω U l q) (h : act (proj J n) x = 0) :
    ∃ y, act (inc J n) y = x := by
  choose y hy using fun t => inc_lift J n (x t) (congrFun h t)
  exact ⟨y,funext hy⟩

@[simp] theorem act_zero (b : M ⟶ N) : act (l := l) (U := U) (Ω := Ω) (n := q) b 0 = 0 :=
  funext fun _ => map_zero _

@[simp] theorem proj_inc_zero (x : Co (syz J n) Ω U l q) :
    act (proj J n) (act (inc J n) x) = 0 :=
  funext fun _ => action_null (row J n).zero _

theorem act_mul (b : M ⟶ N) (z : Coeff R U) (x : Co M Ω U l n) :
    act b (mul z x) = mul z (act b x) :=
  funext fun _ => map_smul _ _ _

theorem cycle_lift (x : Co (syz J n) Ω U l 1) (h : δ x = 0) (hc : U ≤ l.toFinset.sup Ω) :
    ∃ t, δ (aug Ω l t) = x := by
  obtain ⟨y,hy⟩ := row_exact (act (inc J n) x) (by rw [δ_act,h,act_zero])
  have e : δ (act (proj J n) y) = 0 := by rw [δ_act,hy,proj_inc_zero]
  have h' : action (proj J n) U (y .nil) = 0 :=
    aug_inj hc _ (by rw [show aug Ω l (action (proj J n) U (y .nil)) = act (proj J n) y from
      at_zero _ _ rfl]; exact e)
  obtain ⟨t,ht⟩ := inc_lift J n (y .nil) h'
  refine ⟨t,inc_inj J n ?_⟩
  rw [← δ_act,show act (inc J n) (aug Ω l t) = y from at_zero _ _ ht,hy]

def Boundary (J : InjectiveResolution M) : (n : ℕ) → Sec (syz J n) U → Prop
  | 0,x => x = 0
  | n+1,x => ∃ y, action (proj J n) U y = x

def Bottom (J : InjectiveResolution M) (n : ℕ) : (q : ℕ) → Co (syz J n) Ω U l q → Prop
  | 0,y => Boundary J n (y .nil)
  | _+1,_ => True

def Coboundary (J : InjectiveResolution M) (n : ℕ) (x : Co (syz J n) Ω U l (q+1)) : Prop :=
  ∃ y, δ y = x ∧ Bottom J n q y

theorem zero_boundary (J : InjectiveResolution M) (n : ℕ) :
    Boundary (U := U) J n 0 := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0,map_zero _⟩

theorem zero_coboundary (J : InjectiveResolution M) (n q : ℕ) :
    Coboundary (l := l) (U := U) (Ω := Ω) (q := q) J n 0 := by
  refine ⟨0,δ_zero,?_⟩
  cases q with
  | zero => exact zero_boundary J n
  | succ => trivial

theorem bottom_proj (x : Co (term J n) Ω U l q) : Bottom J (n+1) q (act (proj J n) x) := by
  cases q with
  | zero => exact ⟨x .nil,rfl⟩
  | succ => trivial

def Leray (M : SheafOfModules.{0} R) (Ω : I → Opens X) (U : Opens X) (l : List I) : Prop :=
  ∀ {k : ℕ} (t : Pick l (k+1)), Acyclic M (area Ω U t)

theorem Leray.of_intersections (h : Intersections (Acyclic M) Ω l.toFinset U) :
    Leray M Ω U l := by
  intro k t
  rw [area_eq]
  exact h _ (indices_sub t) (indices_nonempty t)

theorem lift_bottom (h : Leray M Ω U l) (x : Co (syz J (n+1)) Ω U l q)
    (hx : Bottom J (n+1) q x) : ∃ z, act (proj J n) z = x := by
  cases q with
  | zero =>
    obtain ⟨y,hy⟩ := (show ∃ y, action (proj J n) U y = x .nil from hx)
    exact ⟨aug Ω l y,at_zero _ _ hy⟩
  | succ q =>
    choose z hz using fun t => surj J n (h t (n+1) (by omega)) (x t)
    exact ⟨z,funext hz⟩

end Oka.Grauert.Cech
