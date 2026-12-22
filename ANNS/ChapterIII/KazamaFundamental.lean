module

public import ANNS.ChapterIII.KazamaOrbit

/-! # ANNS III.2.198–200. Fundamental regions, injective strips and Hausdorff separation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}

theorem from_annulus (p : 0 < r) (hx : x.1 ∈ annulus r R) : x ∈ upstairs :=
  norm_pos_iff.mp (p.trans hx.1)

include A in
theorem iter_mem (u : ℂ) (n : ℤ) (hx : x ∈ upstairs) : iterate a u n x ∈ upstairs :=
  mul_ne_zero (zpow_ne_zero n A.nz) hx

theorem π_iter (n : ℤ) (hx : x ∈ upstairs) :
    π A hu (iterate a u n x) = π A hu x :=
  ((π_fibres A hu hx (iter_mem A u n hx)).mpr ⟨n,rfl⟩).symm

include A in
theorem advance {n : ℤ} (k : 0 < n) (x : ℂ × ℂ) (u : ℂ) :
    ‖a‖*‖x.1‖ ≤ ‖(iterate a u n x).1‖ := by
  change _ ≤ ‖a^n*x.1‖
  rw [norm_mul,norm_zpow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [zpow_one] using zpow_le_zpow_right₀ A.large.le (show (1:ℤ) ≤ n by omega))
    (norm_nonneg _)

include A hu in
theorem retreat {n : ℤ} (k : n < 0) (x : ℂ × ℂ) :
    ‖a‖*‖(iterate a u n x).1‖ ≤ ‖x.1‖ := by
  have j := advance A (neg_pos.mpr k) (iterate a u n x) u
  rwa [iter_comp A hu,neg_add_cancel,iter_zero] at j

theorem π_inj (p : 0 < r) (j : R ≤ ‖a‖*r)
    (hx : x.1 ∈ annulus r R) (hy : y.1 ∈ annulus r R)
    (e : π A hu x = π A hu y) : x = y := by
  obtain ⟨n,rfl⟩ := (π_fibres A hu (from_annulus p hx) (from_annulus p hy)).mp e
  rcases lt_trichotomy n 0 with l|l|l
  · exact ((hx.2.trans_le j).not_ge ((mul_le_mul_of_nonneg_left hy.1.le A.amp.le).trans
      (retreat A hu l x))).elim
  · rw [l,iter_zero]
  exact ((hy.2.trans_le j).not_ge ((mul_le_mul_of_nonneg_left hx.1.le A.amp.le).trans
    (advance A l x u))).elim

include A in
theorem choose_iter (p : 0 < r) (hz : z ≠ 0) :
    ∃ n : ℤ,r ≤ ‖a^n*z‖ ∧ ‖a^n*z‖ < ‖a‖*r := by
  have q := Real.log_pos A.large
  have b := norm_pos_iff.mpr hz
  let t := (Real.log r - Real.log ‖z‖) / Real.log ‖a‖
  let n : ℤ := ⌈t⌉
  have l : Real.log r - Real.log ‖z‖ ≤ n * Real.log ‖a‖ :=
    (div_le_iff₀ q).mp (Int.le_ceil t)
  have k : ((n : ℝ) - 1)*Real.log ‖a‖ < Real.log r - Real.log ‖z‖ :=
    (lt_div_iff₀ q).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one t))
  have g := zpow_pos A.amp n
  refine ⟨n,?_⟩
  rw [norm_mul,norm_zpow,← Real.log_le_log_iff p (mul_pos g b),
    ← Real.log_lt_log_iff (mul_pos g b) (mul_pos A.amp p),
    Real.log_mul g.ne' b.ne',Real.log_mul A.amp.ne' p.ne',Real.log_zpow]
  constructor <;> linarith

theorem representative (v : Total A hu) :
    ∃ x : ℂ × ℂ,A.h ≤ ‖x.1‖ ∧ ‖x.1‖ < A.top ∧ π A hu x = v := by
  obtain ⟨y,rfl⟩ := (project_quotient A hu).surjective v
  obtain ⟨n,i,j⟩ := choose_iter A A.hpos y.property
  exact ⟨iterate a u n y.val,i,j,(π_iter A hu n y.property).trans (π_eq A hu y.property)⟩

instance : T2Space (Total A hu) := by
  rw [t2Space_iff]
  intro v w hv
  obtain ⟨x,l,b,rfl⟩ := representative A hu v
  obtain ⟨y,i,j,rfl⟩ := representative A hu w
  have d := max_lt b j
  obtain ⟨s,k,m⟩ := exists_between (show max ‖x.1‖ ‖y.1‖ / ‖a‖ < A.h from
    (div_lt_iff₀ A.amp).mpr (by rw [mul_comm];exact d))
  have p : 0 < s := (div_nonneg ((norm_nonneg x.1).trans (le_max_left _ _)) A.amp.le).trans_lt k
  have t : max ‖x.1‖ ‖y.1‖ < ‖a‖*s := by rw [mul_comm];exact (div_lt_iff₀ A.amp).mp k
  let S : Set (ℂ × ℂ) := Prod.fst ⁻¹' annulus s (‖a‖*s)
  have h : IsOpen S := (annulus_open _ _).preimage continuous_fst
  have e : S ⊆ upstairs := fun _ hx => from_annulus p hx
  have hx : x ∈ S := ⟨m.trans_le l,(le_max_left _ _).trans_lt t⟩
  have hy : y ∈ S := ⟨m.trans_le i,(le_max_right _ _).trans_lt t⟩
  obtain ⟨B,C,o,r,f,g,n⟩ := t2_separation (show x ≠ y from fun z => hv (congrArg _ z))
  refine ⟨_,_,π_open A hu (o.inter h) (inter_subset_right.trans e),
    π_open A hu (r.inter h) (inter_subset_right.trans e),
    ⟨x,⟨f,hx⟩,rfl⟩,⟨y,⟨g,hy⟩,rfl⟩,?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨X,⟨f',hx'⟩,rfl⟩ ⟨Y,⟨g',hy'⟩,he⟩
  have eq := π_inj A hu p le_rfl hy' hx' he
  exact Set.disjoint_left.mp n f' (eq ▸ g')

end ANNS.ChapterIII.Kazama.Suspension
