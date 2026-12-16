module

public import Oka.MontelNets

/-! A finite set of bounded representatives modulo boundaries, in arbitrary
degree. Four nested covers allow the solutions provided by Leray comparison
to be bounded on the next smaller intersections. -/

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

variable {Γ : I → Opens X} [CompactSpace X]


omit [CompactSpace X] in
theorem bd_coboundary (J : InjectiveResolution (O A)) (x : Hol A Ω U l q) :
    Coboundary J 0 (bd x) := by
  cases q with
  | zero => exact zero_coboundary _ _ _
  | succ q => exact ⟨x,rfl,by trivial⟩

omit [CompactSpace X] in
theorem of_coboundary (J : InjectiveResolution (O A)) {x : Hol A Ω U l (q+1)}
    (hx : Coboundary J 0 x) : ∃ y : Hol A Ω U l q, bd y = x := by
  cases q with
  | zero =>
    obtain ⟨y,hy,hb⟩ := hx
    rw [show y = 0 from at_zero _ _ hb,δ_zero] at hy
    exact ⟨0,hy⟩
  | succ q =>
    obtain ⟨y,hy,_⟩ := hx
    exact ⟨y,hy⟩

omit [CompactSpace X] in
theorem enlarge (k : Λ ≤ Ω) (c : U ≤ l.toFinset.sup Λ)
    (h₁ : Leray (O A) Λ U l) (h₂ : Leray (O A) Ω U l)
    (x : Hol A Λ U l (q+1)) (hx : δ x = 0) :
    ∃ (y : Hol A Ω U l (q+1)) (z : Hol A Λ U l q),
      δ y = 0 ∧ x = Cech.res k le_rfl y + bd z := by
  let J := injectiveResolution (O A)
  obtain ⟨t,ht⟩ := Link.forward (J := J) (x := x) c (Nat.zero_add q) hx
  obtain ⟨y,hy,hz⟩ := Link.backward (J := J) h₂ (Nat.zero_add q) t
  have h := hz.restrict k le_rfl
  rw [rst_id] at h
  have e := (ht.sub h).coboundary h₁ (by rw [sub_self]; exact zero_boundary _ _)
  obtain ⟨z,he⟩ := of_coboundary J e
  change Hol A Ω U l (q+1) at y
  change bd z = x - Cech.res k le_rfl y at he
  exact ⟨y,z,hy,by rw [he]; exact (add_sub_cancel _ _).symm⟩

include sm in
theorem absorb_cycles (a : Inside Δ Λ) (b : Inside Λ Ω) (d : Inside Ω Γ)
    (c : (⊤ : Opens X) ≤ l.toFinset.sup Λ)
    (h₁ : Leray (O A) Λ ⊤ l) (h₂ : Leray (O A) Γ ⊤ l)
    (v : Values Δ ⊤ l (q+1)) (hv : v ∈ cycles A ⊤ l q a.le) :
    ∃ n : ℕ, v ∈ ((n:ℝ)+1) • (cycles A ⊤ l q (a.le.trans b.le) + boundaries A ⊤ l q Δ) := by
  obtain ⟨x,⟨_,hx⟩,rfl⟩ := hv
  obtain ⟨y,z,hy,rfl⟩ := enlarge (b.le.trans d.le) c h₁ h₂ x hx
  obtain ⟨m,hm⟩ := bounded_on d y
  obtain ⟨n,hn⟩ := bounded_on a z
  let r : ℝ := ↑(max m n) + (1:ℝ)
  have hr : 0 < r := by unfold r; positivity
  let Y := scale sm r⁻¹ (Cech.res d.le le_rfl y)
  let Z := scale sm r⁻¹ (Cech.res a.le le_rfl z)
  have ey : limited A Y := scale_limit sm _ hr fun t p =>
    (hm t p).trans (add_le_add_left (Nat.cast_le.mpr (le_max_left _ _)) _)
  have ez : limited A Z := scale_limit sm _ hr fun t p =>
    (hn t p).trans (add_le_add_left (Nat.cast_le.mpr (le_max_right _ _)) _)
  have dy : δ Y = 0 := by unfold Y; rw [δ_scale,δ_res,hy,res_zero,scale_zero]
  refine ⟨max m n,_,⟨_,⟨Y,⟨ey,dy⟩,rfl⟩,_,⟨Z,⟨ez,trivial⟩,rfl⟩,rfl⟩,?_⟩
  dsimp only [Y,Z]
  rw [res_scale,val_scale,bd_scale,val_scale,← smul_add,smul_inv_smul₀ hr.ne',
    res_add,val_add,res_res,res_res,res_bd]

/- Finitely many large cocycles, simultaneously valid for every class. -/
include sm in
theorem finite_cycles (a : Inside Δ Λ) (b : Inside Λ Ω) (d : Inside Ω Γ)
    (c : (⊤ : Opens X) ≤ l.toFinset.sup Λ)
    (h₁ : Leray (O A) Λ ⊤ l) (h₂ : Leray (O A) Γ ⊤ l) (q : ℕ) :
    ∃ s : Set (Values Δ ⊤ l (q+1)), s.Finite ∧ s ⊆ cycles A ⊤ l q (a.le.trans b.le) ∧
      ∀ x : Hol A Γ ⊤ l (q+1), δ x = 0 →
        val A (Cech.res (a.le.trans (b.le.trans d.le)) le_rfl x) ∈
          Submodule.span ℝ (s ∪ boundaries A ⊤ l q Δ) := by
  obtain ⟨s,hs,he,h⟩ := Disk.finite_mod (cycles_body sm a.le)
    (cycles_body sm (a.le.trans b.le)) (boundaries_body sm)
    (nets sm b a.le) (absorb_cycles sm a b d c h₁ h₂ (q := q))
  refine ⟨s,hs,he,?_⟩
  intro x hx
  have h' : Inside Λ Γ := fun i => (b i).trans (d.le i)
  obtain ⟨m,hm⟩ := bounded_on h' x
  let r := (m:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  have ht := h ⟨_,⟨scale_limit sm _ hr hm,by rw [δ_scale,δ_res,hx,res_zero,scale_zero]⟩,rfl⟩
  have hv := (Submodule.span ℝ (s ∪ boundaries A ⊤ l q Δ)).smul_mem r ht
  dsimp only at hv
  rwa [res_scale,val_scale,smul_inv_smul₀ hr.ne',res_res] at hv

end Oka.Grauert.Compact
