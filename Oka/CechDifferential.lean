module

public import Oka.CechIndices

/-! The alternating differential, written by separating tuples which contain
the first vertex from those which do not. Naturality in all three arguments. -/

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


abbrev aug (Ω : I → Opens X) (l : List I) (x : Sec M U) : Co M Ω U l 0 := unit l x

def δ : {U : Opens X} → {l : List I} → {n : ℕ} → Co M Ω U l n → Co M Ω U l (n+1)
  | _,[],_,_ => fun t => nomatch t
  | _,_a::l,0,x => join (δ (aug Ω l (x .nil))) (aug Ω l (rst M inf_le_left (x .nil)))
  | _,_a::_,_+1,x => join (δ (fst x)) (res le_rfl inf_le_left (fst x) - δ (snd x))

theorem empty_ext (x y : Co M Ω U [] (n+1)) : x = y := by
  funext t
  cases t

@[simp] theorem fst_δ₀ (x : Co M Ω U (a::l) 0) :
    fst (δ x) = δ (aug Ω l (x .nil)) := rfl

@[simp] theorem snd_δ₀ (x : Co M Ω U (a::l) 0) :
    snd (δ x) = aug Ω l (rst M inf_le_left (x .nil)) := rfl

@[simp] theorem fst_δ (x : Co M Ω U (a::l) (n+1)) :
    fst (δ x) = δ (fst x) := rfl

@[simp] theorem snd_δ (x : Co M Ω U (a::l) (n+1)) :
    snd (δ x) = res le_rfl inf_le_left (fst x) - δ (snd x) := rfl

@[simp] theorem fst_join (x : Co M Ω U l (n+1)) (y : Co M Ω (U ⊓ Ω a) l n) :
    fst (join (a := a) x y) = x := rfl

@[simp] theorem snd_join (x : Co M Ω U l (n+1)) (y : Co M Ω (U ⊓ Ω a) l n) :
    snd (join (a := a) x y) = y := rfl

@[simp] theorem fst_add (x y : Co M Ω U (a::l) (n+1)) :
    fst (x+y) = fst x + fst y := rfl

@[simp] theorem snd_add (x y : Co M Ω U (a::l) (n+1)) :
    snd (x+y) = snd x + snd y := rfl

@[simp] theorem fst_sub (x y : Co M Ω U (a::l) (n+1)) :
    fst (x-y) = fst x - fst y := rfl

@[simp] theorem snd_sub (x y : Co M Ω U (a::l) (n+1)) :
    snd (x-y) = snd x - snd y := rfl

@[simp] theorem fst_zero : fst (0 : Co M Ω U (a::l) (n+1)) = 0 := rfl
@[simp] theorem snd_zero : snd (0 : Co M Ω U (a::l) (n+1)) = 0 := rfl

@[simp] theorem fst_res (h : Λ ≤ Ω) (i : V ≤ U) (x : Co M Ω U (a::l) (n+1)) :
    fst (res h i x) = res h i (fst x) := rfl
@[simp] theorem snd_res (h : Λ ≤ Ω) (i : V ≤ U) (x : Co M Ω U (a::l) (n+1)) :
    snd (res h i x) = res h (inf_le_inf i (h a)) (snd x) := rfl

@[simp] theorem fst_act (b : M ⟶ N) (x : Co M Ω U (a::l) (n+1)) :
    fst (act b x) = act b (fst x) := rfl
@[simp] theorem snd_act (b : M ⟶ N) (x : Co M Ω U (a::l) (n+1)) :
    snd (act b x) = act b (snd x) := rfl
@[simp] theorem act_sub (b : M ⟶ N) (x y : Co M Ω U l n) :
    act b (x-y) = act b x - act b y := by funext t; exact map_sub _ _ _

@[simp] theorem fst_mul (z : Coeff R U) (x : Co M Ω U (a::l) (n+1)) :
    fst (mul z x) = mul z (fst x) := rfl
@[simp] theorem snd_mul (z : Coeff R U) (x : Co M Ω U (a::l) (n+1)) :
    snd (mul z x) = mul (ρ R inf_le_left z) (snd x) := by
  funext t
  simp only [mul,snd,Transfer.rr]
  rfl

@[simp] theorem mul_sub (z : Coeff R U) (x y : Co M Ω U l n) :
    mul z (x-y) = mul z x - mul z y := by funext t; exact smul_sub _ _ _

theorem at_zero (x y : Co M Ω U l 0) (he : x .nil = y .nil) : x = y := by
  funext t
  cases t
  exact he

@[simp] theorem δ_add (x y : Co M Ω U l n) : δ (x+y) = δ x + δ y := by
  induction l generalizing n U with
  | nil => exact empty_ext _ _
  | cons a l ih =>
    cases n with
    | zero =>
      apply pair_ext
      · rw [fst_δ₀,fst_add,fst_δ₀,fst_δ₀,← ih]
        exact congrArg δ (at_zero _ _ rfl)
      · apply at_zero
        exact map_add (M.val.map (homOfLE (inf_le_left (a := U) (b := Ω a))).op).hom (x .nil) (y .nil)
    | succ n =>
      apply pair_ext
      · rw [fst_δ,fst_add,fst_add,fst_δ,fst_δ,ih]
      · simp only [snd_δ,snd_add,fst_add,res_add,ih]
        abel

@[simp] theorem δ_zero : δ (0 : Co M Ω U l n) = 0 := by
  simpa using (δ_add (0 : Co M Ω U l n) 0).symm

@[simp] theorem δ_sub (x y : Co M Ω U l n) : δ (x-y) = δ x - δ y := by
  rw [eq_sub_iff_add_eq,← δ_add,sub_add_cancel]

theorem δ_res (h : Λ ≤ Ω) (i : V ≤ U) (x : Co M Ω U l n) :
    δ (res h i x) = res h i (δ x) := by
  induction l generalizing n U V with
  | nil => exact empty_ext _ _
  | cons a l ih =>
    cases n with
    | zero =>
      apply pair_ext
      · rw [fst_δ₀,fst_res,fst_δ₀,← ih]
        exact congrArg δ (at_zero _ _ rfl)
      · apply at_zero
        exact (rst_rst M (inf_le_left (b := Λ a)) i (x .nil)).trans
          (rst_rst M (inf_le_inf i (h a)) inf_le_left (x .nil)).symm
    | succ n =>
      apply pair_ext
      · rw [fst_δ,fst_res,fst_res,fst_δ,ih]
      · rw [snd_δ,fst_res,snd_res,snd_res,snd_δ,res_sub,ih,res_res,res_res]

theorem δ_act (b : M ⟶ N) (x : Co M Ω U l n) : δ (act b x) = act b (δ x) := by
  induction l generalizing n U with
  | nil => exact empty_ext _ _
  | cons a l ih =>
    cases n with
    | zero =>
      apply pair_ext
      · rw [fst_δ₀,fst_act,fst_δ₀,← ih]
        exact congrArg δ (at_zero _ _ rfl)
      · apply at_zero
        exact (action_res b (inf_le_left (b := Ω a)) (x .nil)).symm
    | succ n =>
      apply pair_ext
      · rw [fst_δ,fst_act,fst_act,fst_δ,ih]
      · rw [snd_δ,fst_act,snd_act,snd_act,snd_δ,act_sub,ih,act_res]

theorem δ_mul (z : Coeff R U) (x : Co M Ω U l n) : δ (mul z x) = mul z (δ x) := by
  induction l generalizing n U with
  | nil => exact empty_ext _ _
  | cons a l ih =>
    cases n with
    | zero =>
      apply pair_ext
      · rw [fst_δ₀,fst_mul,fst_δ₀,← ih]
        exact congrArg δ (at_zero _ _ rfl)
      · apply at_zero
        change rst M (inf_le_left (b := Ω a)) (ρ R le_rfl z • x .nil) =
          ρ R (inf_le_left (b := Ω a)) z • rst M (inf_le_left (b := Ω a)) (x .nil)
        rw [ρ_id,rst_smul]
        rfl
    | succ n =>
      apply pair_ext
      · rw [fst_δ,fst_mul,fst_mul,fst_δ,ih]
      · rw [snd_δ,fst_mul,snd_mul,snd_mul,snd_δ,mul_sub,ih,res_mul]

@[simp] theorem δδ (x : Co M Ω U l n) : δ (δ x) = 0 := by
  induction l generalizing n U with
  | nil => exact empty_ext _ _
  | cons a l ih =>
    cases n with
    | zero =>
      apply pair_ext
      · rw [fst_δ,fst_δ₀,ih,fst_zero]
      · rw [snd_δ,fst_δ₀,snd_δ₀,snd_zero,sub_eq_zero,← δ_res]
        exact congrArg δ (at_zero _ _ rfl)
    | succ n =>
      apply pair_ext
      · rw [fst_δ,fst_δ,ih,fst_zero]
      · rw [snd_δ,fst_δ,snd_δ,snd_zero,δ_sub,ih,sub_zero,δ_res,sub_self]

end Oka.Grauert.Cech
