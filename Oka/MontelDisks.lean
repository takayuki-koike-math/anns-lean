module

public import Oka.MontelCochains

/-! Real scalar operations and the compact disks used for Čech cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Compact
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X]
variable {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
open Stein Cech Montel
variable {A : Functions X} {q : ℕ}
variable {T : Type} [TopologicalSpace T]
variable (sm : Smooth A)
open scoped Pointwise



def scalar (sm : Smooth A) (U : Opens X) (r : ℝ) : Coeff A.R U :=
  ((sm U).some.backward (fun _ => ↑r) (fun _ => analyticAt_const)).choose

@[simp] theorem ev_scalar (r : ℝ) (x : U) : A.ev x (scalar sm U r) = (r:ℂ) :=
  congrFun (((sm U).some.backward (fun _ => ↑r) (fun _ => analyticAt_const)).choose_spec) x

@[simp] theorem res_scalar (i : V ≤ U) (r : ℝ) :
    ρ A.R i (scalar sm U r) = scalar sm V r := by
  apply A.ext
  intro x
  rw [A.res,ev_scalar,ev_scalar]

def scale (sm : Smooth A) (r : ℝ) (x : Hol A Ω U l n) := Cech.mul (scalar sm U r) x

@[simp] theorem val_scale (r : ℝ) (x : Hol A Ω U l n) :
    val A (scale sm r x) = r • val A x := by
  funext t p
  rw [scale,val_mul,ev_scalar]
  exact Complex.real_smul.symm

@[simp] theorem δ_scale (r : ℝ) (x : Hol A Ω U l n) :
    δ (scale sm r x) = scale sm r (δ x) := δ_mul _ _

@[simp] theorem scale_zero (r : ℝ) :
    scale sm r (0 : Hol A Ω U l n) = 0 := by
  apply val_inj A
  rw [val_scale,val_zero,smul_zero]

@[simp] theorem res_scale (h : Λ ≤ Ω) (i : V ≤ U) (r : ℝ) (x : Hol A Ω U l n) :
    Cech.res h i (scale sm r x) = scale sm r (Cech.res h i x) := by
  unfold scale
  rw [res_mul,res_scalar]

def bd (x : Hol A Ω U l q) : Hol A Ω U l (q+1) := if q = 0 then 0 else δ x

@[simp] theorem bd_zero : bd (0 : Hol A Ω U l q) = 0 := by simp [bd]
@[simp] theorem bd_add (x y : Hol A Ω U l q) : bd (x + y) = bd x + bd y := by
  unfold bd
  split <;> simp

@[simp] theorem bd_scale (r : ℝ) (x : Hol A Ω U l q) :
    bd (scale sm r x) = scale sm r (bd x) := by
  unfold bd
  split <;> simp

theorem res_bd (h : Λ ≤ Ω) (i : V ≤ U) (x : Hol A Ω U l q) :
    Cech.res h i (bd x) = bd (Cech.res h i x) := by
  unfold bd
  split <;> simp [δ_res]

theorem limited_zero : limited A (0 : Hol A Ω U l n) := by
  intro t p
  rw [val_zero]
  simp

theorem limited_combo (x y : Hol A Ω U l n) (hx : limited A x) (hy : limited A y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    limited A (scale sm a x + scale sm b y) := by
  intro t p
  rw [val_add,val_scale,val_scale,Pi.add_apply,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,Pi.smul_apply,Pi.smul_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  simpa only [mul_one,he] using add_le_add (mul_le_mul_of_nonneg_left (hx t p) ha)
    (mul_le_mul_of_nonneg_left (hy t p) hb)

theorem limited_neg (x : Hol A Ω U l n) (hx : limited A x) : limited A (scale sm (-1) x) := by
  intro t p
  simpa [val_scale] using (show ‖val A x t p‖ ≤ 1 from hx t p)

def cycles (A : Functions X) (U : Opens X) (l : List I) (q : ℕ) (k : Λ ≤ Ω) :
    Set (Values Λ U l (q+1)) :=
  (fun x => val A (Cech.res k le_rfl x)) '' {x | limited A x ∧ δ x = 0}

def boundaries (A : Functions X) (U : Opens X) (l : List I) (q : ℕ) (Ω : I → Opens X) :
    Set (Values Ω U l (q+1)) :=
  (fun x => val A (bd x)) '' {x | limited A x ∧ True}

include sm in
theorem cycles_body (k : Λ ≤ Ω) : Disk.Body (cycles A U l q k) := by
  constructor
  · exact compact_image sm _ (fun x h => closed_cycle x h) _ (fun _ h => (h.restrict _ _).continuous)
  · rintro _ ⟨x,⟨hx,dx⟩,rfl⟩ _ ⟨y,⟨hy,dy⟩,rfl⟩ a b ha hb he
    exact ⟨_,⟨limited_combo sm x y hx hy ha hb he,by simp [dx,dy]⟩,by simp⟩
  · rintro _ ⟨x,⟨hx,dx⟩,rfl⟩
    exact ⟨_,⟨limited_neg sm x hx,by simp [dx]⟩,by simp⟩
  · exact ⟨0,⟨limited_zero,δ_zero⟩,by simp⟩

include sm in
theorem boundaries_body : Disk.Body (boundaries A U l q Ω) := by
  constructor
  · apply compact_image sm (fun _ => True) (fun _ _ => isClosed_univ)
    intro T t x h
    cases q with
    | zero =>
      change Continuous (fun _ : T => val A (0 : Hol A Ω U l 1))
      exact continuous_const
    | succ n => exact h.diff.continuous
  · rintro _ ⟨x,⟨hx,_⟩,rfl⟩ _ ⟨y,⟨hy,_⟩,rfl⟩ a b ha hb he
    exact ⟨_,⟨limited_combo sm x y hx hy ha hb he,trivial⟩,by simp⟩
  · rintro _ ⟨x,⟨hx,_⟩,rfl⟩
    exact ⟨_,⟨limited_neg sm x hx,trivial⟩,by simp⟩
  · exact ⟨0,⟨limited_zero,trivial⟩,by simp⟩

end Oka.Grauert.Compact
