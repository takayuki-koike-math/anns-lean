module

public import Oka.GrauertCover

/-! Finite ordered Čech cochains, including the augmentation as column zero.
The vertices are taken in list order. Empty intersections cause no exceptions. -/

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


/-- A choice of n positions in a list. Repeated positions are excluded. -/
inductive Pick {I : Type} : List I → ℕ → Type
  | nil {l : List I} : Pick l 0
  | skip {l : List I} {a : I} {n : ℕ} : Pick l (n+1) → Pick (a::l) (n+1)
  | take {l : List I} {a : I} {n : ℕ} : Pick l n → Pick (a::l) (n+1)

theorem Pick.bound (t : Pick l n) : n ≤ l.length := by
  induction t with
  | nil => exact Nat.zero_le _
  | skip _ ih => exact ih.trans (Nat.le_succ _)
  | take _ ih => exact Nat.succ_le_succ ih

instance : Finite (Pick l n) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => exact Finite.of_surjective (fun _ : Unit => Pick.nil) (by rintro ⟨⟩; exact ⟨(),rfl⟩)
    | succ n => exact @Finite.of_injective _ Empty _ (fun t => nomatch t) (by rintro ⟨⟩)
  | cons a l ih =>
    cases n with
    | zero => exact Finite.of_surjective (fun _ : Unit => Pick.nil) (by rintro ⟨⟩; exact ⟨(),rfl⟩)
    | succ n =>
      let _ := @ih (n+1)
      let _ := @ih n
      apply Finite.of_surjective (Sum.elim Pick.skip Pick.take :
        Pick l (n+1) ⊕ Pick l n → Pick (a::l) (n+1))
      intro t
      cases t with
      | skip t => exact ⟨.inl t,rfl⟩
      | take t => exact ⟨.inr t,rfl⟩

def area (Ω : I → Opens X) (U : Opens X) : {l : List I} → {n : ℕ} → Pick l n → Opens X
  | _,_,.nil => U
  | _,_,.skip t => area Ω U t
  | a::_,_,.take t => area Ω (U ⊓ Ω a) t

theorem area_le (t : Pick l n) : area Ω U t ≤ U := by
  induction t generalizing U with
  | nil => exact le_rfl
  | skip _ ih => exact ih
  | take _ ih => exact ih.trans inf_le_left

theorem mono (h : Λ ≤ Ω) (i : V ≤ U) (t : Pick l n) : area Λ V t ≤ area Ω U t := by
  induction t generalizing V U with
  | nil => exact i
  | skip _ ih => exact ih i
  | take _ ih => exact ih (inf_le_inf i (h _))

theorem area_inf (Ω : I → Opens X) (U V : Opens X) (t : Pick l n) :
    area Ω (U ⊓ V) t = U ⊓ area Ω V t := by
  induction t generalizing V with
  | nil => rfl
  | skip t ih => exact ih _
  | @take l a n t ih =>
    change area Ω ((U ⊓ V) ⊓ Ω a) t = U ⊓ area Ω (V ⊓ Ω a) t
    rw [inf_assoc,ih]

def indices : {l : List I} → {n : ℕ} → Pick l n → Finset I
  | _,_,.nil => ∅
  | _,_,.skip t => indices t
  | a::_,_,.take t => insert a (indices t)

theorem indices_sub (t : Pick l n) : indices t ⊆ l.toFinset := by
  induction t with
  | nil => exact Finset.empty_subset _
  | skip t ih => rw [List.toFinset_cons]; exact ih.trans (Finset.subset_insert _ _)
  | take t ih => rw [List.toFinset_cons]; exact Finset.insert_subset_insert _ ih

theorem indices_nonempty (t : Pick l (n+1)) : (indices t).Nonempty := by
  induction l with
  | nil => cases t
  | cons a l ih =>
    cases t with
    | skip t => exact ih t
    | take t => exact Finset.insert_nonempty _ _

theorem area_eq (t : Pick l n) (U : Opens X) :
    area Ω U t = U ⊓ (indices t).inf Ω := by
  induction t generalizing U with
  | nil => simp [indices,area]
  | skip t ih => exact ih _
  | @take l a n t ih =>
    change area Ω (U ⊓ Ω a) t = U ⊓ (insert a (indices t) : Finset I).inf Ω
    rw [ih,Finset.inf_insert,inf_assoc]

abbrev Co (M : SheafOfModules.{0} R) (Ω : I → Opens X) (U : Opens X) (l : List I) (n : ℕ) :=
  ∀ t : Pick l n, Sec M (area Ω U t)

def unit (l : List I) (x : Sec M U) : Co M Ω U l 0
  | .nil => x

@[simp] theorem unit_val (x : Sec M U) : unit (Ω := Ω) l x .nil = x := rfl

@[simp] theorem eta (x : Co M Ω U l 0) : unit (Ω := Ω) l (x .nil) = x := by
  funext t
  cases t
  rfl

def fst (x : Co M Ω U (a::l) (n+1)) : Co M Ω U l (n+1) := fun t => x (.skip t)

def snd (x : Co M Ω U (a::l) (n+1)) : Co M Ω (U ⊓ Ω a) l n := fun t => x (.take t)

def join (x : Co M Ω U l (n+1)) (y : Co M Ω (U ⊓ Ω a) l n) : Co M Ω U (a::l) (n+1)
  | .skip t => x t
  | .take t => y t

theorem pair_ext {x y : Co M Ω U (a::l) (n+1)} (h : fst x = fst y) (k : snd x = snd y) :
    x = y := by
  funext t
  cases t with
  | skip t => exact congrFun h t
  | take t => exact congrFun k t

def res (h : Λ ≤ Ω) (i : V ≤ U) (x : Co M Ω U l n) : Co M Λ V l n :=
  fun t => rst M (mono h i t) (x t)

def act (b : M ⟶ N) (x : Co M Ω U l n) : Co N Ω U l n :=
  fun t => action b _ (x t)

def mul (z : Coeff R U) (x : Co M Ω U l n) : Co M Ω U l n :=
  fun t => ρ R (area_le (Ω := Ω) t) z • x t

@[simp] theorem res_res (h' : Δ ≤ Λ) (h : Λ ≤ Ω) (j : W ≤ V) (i : V ≤ U)
    (x : Co M Ω U l n) : res h' j (res h i x) = res (h'.trans h) (j.trans i) x := by
  funext t
  exact rst_rst _ _ _ _

@[simp] theorem res_id (x : Co M Ω U l n) : res le_rfl le_rfl x = x := by
  funext t
  exact rst_id _ _

@[simp] theorem res_add (h : Λ ≤ Ω) (i : V ≤ U) (x y : Co M Ω U l n) :
    res h i (x+y) = res h i x + res h i y := by funext t; exact map_add _ _ _

@[simp] theorem res_sub (h : Λ ≤ Ω) (i : V ≤ U) (x y : Co M Ω U l n) :
    res h i (x-y) = res h i x - res h i y := by funext t; exact map_sub _ _ _

@[simp] theorem res_zero (h : Λ ≤ Ω) (i : V ≤ U) :
    res (M := M) (l := l) (n := n) h i 0 = 0 := by funext t; exact rst_zero _ _

theorem act_res (b : M ⟶ N) (h : Λ ≤ Ω) (i : V ≤ U) (x : Co M Ω U l n) :
    act b (res h i x) = res h i (act b x) := by funext t; exact action_res _ _ _

theorem res_mul (h : Λ ≤ Ω) (i : V ≤ U) (z : Coeff R U) (x : Co M Ω U l n) :
    res h i (mul z x) = mul (ρ R i z) (res h i x) := by
  funext t
  simp only [res,mul,rst_smul,Transfer.rr]

end Oka.Grauert.Cech
