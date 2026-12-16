module

public import Oka.SteinMatrices

/-! Scalar coordinates on finite products of intersections. Entries of one
block may live on intersections of different lengths. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Blocks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cech Montel
open Compact (Inside scalar ev_scalar)
open scoped Pointwise
variable {X I : Type} [TopologicalSpace X] {A : Functions X} {l : List I}
variable {M : SheafOfModules.{0} A.R}
variable {Ω Λ Γ Δ : I → Opens X} {n q : ℕ}
variable (sm : Smooth A)


abbrev Place (l : List I) := Σ n : ℕ, Pick l n
structure Layout (l : List I) where
  ι : Type
  f : Fintype ι
  at' : ι → Place l
  pos : ∀ u, 0 < (at' u).1

instance (P : Layout l) : Fintype P.ι := P.f
abbrev dom (P : Layout l) (Ω : I → Opens X) (u : P.ι) := area Ω ⊤ (P.at' u).2
abbrev Vec (A : Functions X) (P : Layout l) (Ω : I → Opens X) := ∀ u, Coeff A.R (dom P Ω u)
abbrev Raw (P : Layout l) (Ω : I → Opens X) := ∀ u, dom P Ω u → ℂ

variable {P Q : Layout l}
def read (x : Vec A P Ω) : Raw P Ω := fun u p => A.ev p (x u)
def trim (k : Λ ≤ Ω) (x : Vec A P Ω) : Vec A P Λ :=
  fun u => ρ A.R (mono k le_rfl (P.at' u).2) (x u)
def times (sm : Smooth A) (r : ℝ) (x : Vec A P Ω) : Vec A P Ω :=
  fun u => scalar sm _ r * x u

theorem read_inj : Function.Injective (read (A := A) (P := P) (Ω := Ω)) :=
  fun _ _ h => funext fun u => A.ext (congrFun (congrFun h u))

@[simp] theorem read_add (x y : Vec A P Ω) : read (x+y) = read x + read y :=
  funext fun _ => funext fun _ => map_add _ _ _
@[simp] theorem read_sub (x y : Vec A P Ω) : read (x-y) = read x - read y :=
  funext fun _ => funext fun _ => map_sub _ _ _
@[simp] theorem read_zero : read (0 : Vec A P Ω) = 0 :=
  funext fun _ => funext fun _ => map_zero _
@[simp] theorem read_times (r : ℝ) (x : Vec A P Ω) : read (times sm r x) = r • read x := by
  funext u p
  change A.ev p (scalar sm _ r * x u) = _
  rw [map_mul,ev_scalar]
  exact Complex.real_smul.symm
theorem read_trim (k : Λ ≤ Ω) (x : Vec A P Ω) (u : P.ι) (p : dom P Λ u) :
    read (trim k x) u p = read x u ⟨p.val,mono k le_rfl (P.at' u).2 p.property⟩ := A.res _ _ _

@[simp] theorem trim_add (k : Λ ≤ Ω) (x y : Vec A P Ω) :
    trim k (x+y) = trim k x + trim k y := funext fun _ => map_add _ _ _
@[simp] theorem trim_sub (k : Λ ≤ Ω) (x y : Vec A P Ω) :
    trim k (x-y) = trim k x - trim k y := funext fun _ => map_sub _ _ _
@[simp] theorem trim_trim (h : Δ ≤ Λ) (k : Λ ≤ Ω) (x : Vec A P Ω) :
    trim h (trim k x) = trim (h.trans k) x := funext fun _ => Transfer.rr _ _ _
@[simp] theorem trim_id (x : Vec A P Ω) : trim le_rfl x = x :=
  funext fun _ => ρ_id _
@[simp] theorem trim_zero (k : Λ ≤ Ω) : trim k (0 : Vec A P Ω) = 0 :=
  funext fun _ => map_zero _
@[simp] theorem trim_times (k : Λ ≤ Ω) (r : ℝ) (x : Vec A P Ω) :
    trim k (times sm r x) = times sm r (trim k x) := by
  funext u
  simp only [trim,times,map_mul,Compact.res_scalar]

def small (x : Vec A P Ω) := ∀ u p, ‖read x u p‖ ≤ 1
def box (A : Functions X) (P : Layout l) (Ω : I → Opens X) :=
  {x : Raw P Ω | ∀ u, x u ∈ ballSet A (dom P Ω u)}

theorem small.mem {x : Vec A P Ω} (h : small x) : read x ∈ box A P Ω :=
  fun u => ⟨⟨x u,rfl⟩,h u⟩

theorem of_mem {v : Raw P Ω} (h : v ∈ box A P Ω) : ∃ x : Vec A P Ω, read x = v := by
  choose x hx using fun u => (h u).1
  exact ⟨x,funext hx⟩

theorem small_zero : small (0 : Vec A P Ω) := by intro u p; simp
theorem small.neg {x : Vec A P Ω} (h : small x) : small (times sm (-1) x) := by
  intro u p
  simpa only [read_times,neg_one_smul,Pi.neg_apply,norm_neg] using
    (show ‖read x u p‖ ≤ 1 from h u p)

theorem small.combo {x y : Vec A P Ω} (h : small x) (k : small y)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (e : r+s = 1) :
    small (times sm r x + times sm s y) := by
  intro u p
  simp only [read_add,read_times,Pi.add_apply,Pi.smul_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
  simpa only [mul_one,e] using add_le_add (mul_le_mul_of_nonneg_left (h u p) hr)
    (mul_le_mul_of_nonneg_left (k u p) hs)

theorem small_of (x : Vec A P Ω) {r : ℝ} (hr : 0 < r) (h : ∀ u p, ‖read x u p‖ ≤ r) :
    small (times sm r⁻¹ x) := by
  intro u p
  rw [read_times,Pi.smul_apply,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
  exact (mul_le_mul_of_nonneg_left (h u p) (inv_pos.mpr hr).le).trans_eq (inv_mul_cancel₀ hr.ne')

structure Step (Λ Ω : I → Opens X) : Prop where
  inside : Inside Λ Ω
  rc : ∀ j, IsCompact (closure (Λ j : Set X))

theorem Step.le (h : Step Λ Ω) : Λ ≤ Ω := h.inside.le

theorem Step.area_subset (h : Step Λ Ω) (t : Pick l n) :
    closure (area Λ ⊤ t : Set X) ⊆ area Ω ⊤ t := h.inside.area_subset t

theorem Step.rc_area (h : Step Λ Ω) (t : Pick l (n+1)) :
    IsCompact (closure (area Λ ⊤ t : Set X)) := by
  obtain ⟨i,hi⟩ := indices_nonempty t
  apply (h.rc i).of_isClosed_subset isClosed_closure
  apply closure_mono
  change area Λ ⊤ t ≤ Λ i
  rw [area_eq,top_inf_eq]
  exact Finset.inf_le hi

theorem Step.compact (h : Step Λ Ω) (t : Pick l n) (hn : 0 < n) :
    IsCompact (Compact.core Λ Ω t) := by
  cases n with
  | zero => omega
  | succ n => exact Presentation.compact_down (h.area_subset t) (h.rc_area t)

theorem bounded (h : Step Λ Ω) (x : Vec A P Ω) :
    ∃ N : ℕ, ∀ u p, ‖read (trim h.le x) u p‖ ≤ (N:ℝ)+1 := by
  have hb (u : P.ι) : ∃ N : ℕ, ∀ p ∈ Compact.core Λ Ω (P.at' u).2, ‖read x u p‖ ≤ (N:ℝ) := by
    obtain ⟨r,hr⟩ := (h.compact (P.at' u).2 (P.pos u)).exists_bound_of_continuousOn (A.cont (x u)).continuousOn
    obtain ⟨N,hN⟩ := exists_nat_gt r
    exact ⟨N,fun p hp => (hr p hp).trans hN.le⟩
  choose N hn using hb
  refine ⟨Finset.univ.sup N,fun u p => ?_⟩
  rw [read_trim]
  exact (hn u _ (subset_closure p.property)).trans
    ((Nat.cast_le.mpr (Finset.le_sup (f := N) (Finset.mem_univ u))).trans (by linarith))

include sm in
theorem near (h : Step Λ Ω) {x : Vec A P Ω} (hx : small x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 (read x), ∀ u, y u ∈ ballSet A (dom P Ω u) →
      ∀ p ∈ Compact.core Λ Ω (P.at' u).2, dist (read x u p) (y u p) < ε := by
  apply eventually_all.mpr
  intro u
  have hy := Montel.uniform (sm _).some (h.compact (P.at' u).2 (P.pos u))
    (subset_closure (hx.mem u)) he
  filter_upwards [((continuous_apply u).tendsto (read x)).eventually hy] with y h' hy'
  exact h' (subset_closure hy')

end Oka.Grauert.Blocks
