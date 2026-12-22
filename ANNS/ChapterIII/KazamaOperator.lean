module

public import ANNS.ChapterIII.KazamaFunctions

/-! # ANNS III.2.198–199. The continuous rotation difference on the fibre and its kernel -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology

def stable (u : ℂ) (U : Opens ℂ) : Prop := ∀ z ∈ U,u*z ∈ U

theorem stable_star (p : u ≠ 0) : stable u starPlane :=
  fun _ hz => mul_ne_zero p hz

def rot (p : stable u U) : C(↥U,↥U) :=
  ⟨fun z => ⟨u * z.val,p z.val z.property⟩,
    (continuous_const.mul continuous_subtypeVal).subtype_mk _⟩

def shift (p : stable u U) : Hol U →L[ℂ] Hol U :=
  ((ContinuousMap.compCLM ℂ ℂ (rot p)).comp (Hol U).subtypeL).codRestrict (Hol U) (by
    intro f z hz
    have h := f.property (u*z) (p z hz)
    apply (h.comp (analyticAt_const.mul analyticAt_id)).congr
    filter_upwards [U.isOpen.eventually_mem hz] with y hy
    change extend f.val (u*y) = extend _ y
    rw [extend_eq _ hy,extend_eq _ (p y hy)]
    rfl)

def difference {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (f : E →L[ℂ] E) : E →L[ℂ] E :=
  f - ContinuousLinearMap.id ℂ E

def D (p : stable u U) : Hol U →L[ℂ] Hol U :=
  difference (E:=↥(Hol U)) (shift p)

theorem D_apply (p : stable u U) (f : Hol U) (z : U) :
    (D p f).val z = f.val (rot p z) - f.val z := rfl

theorem D_eval (p : stable u U) (f : Hol U) (hz : z ∈ U) :
    extend (D p f).val z = extend f.val (u*z) - extend f.val z := by
  rw [extend_eq _ hz,D_apply,extend_eq _ hz,extend_eq _ (p z hz)]
  rfl

theorem powers_injective (hu : ‖u‖ = 1) (k : Nonresonant u) :
    Injective (fun n : ℕ => u^n) := by
  have t : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];exact one_ne_zero)
  have j {n m : ℕ} (h : n < m) (a : u^n = u^m) : False := by
    apply k (m-n) (Nat.sub_pos_of_lt h)
    apply mul_left_cancel₀ (pow_ne_zero n t)
    rw [← pow_add,Nat.add_sub_of_le h.le,mul_one,a]
  intro n m e
  rcases lt_trichotomy n m with h|h|h
  · exact (j h e).elim
  · exact h
  · exact (j h e.symm).elim

theorem star_connected : _root_.IsPreconnected (starPlane : Set ℂ) := by
  have e : (starPlane : Set ℂ) = range Complex.exp := by
    ext z
    constructor
    · exact fun hz => ⟨Complex.log z,Complex.exp_log hz⟩
    rintro ⟨y,rfl⟩
    exact Complex.exp_ne_zero y
  rw [e]
  exact isPreconnected_range Complex.continuous_exp

theorem invariant_constant (hu : ‖u‖ = 1) (k : Nonresonant u) {f : ℂ → ℂ}
    (hf : OnPunctured f) (e : ∀ z : ℂ,z ≠ 0 → f (u*z) = f z)
    (hz : z ≠ 0) : f z = f 1 := by
  let S := range (fun n : ℕ => u^n)
  have m : S ⊆ sphere (0:ℂ) 1 := by
    rintro _ ⟨n,rfl⟩
    rw [mem_sphere_zero_iff_norm,norm_pow,hu,one_pow]
  obtain ⟨w,hw,ha⟩ := (Set.infinite_range_of_injective (powers_injective hu k)).exists_accPt_of_subset_isCompact
    (isCompact_sphere _ _) m
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw];exact one_ne_zero)
  have hh : ∀ n : ℕ, f (u^n) = f 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ',e _ (norm_ne_zero_iff.mp (by rw [norm_pow,hu,one_pow];exact one_ne_zero)),ih]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (f:=f) (g:=fun _ => f 1) (U:=(starPlane : Set ℂ))
    hf analyticOnNhd_const star_connected (z₀:=w) hn ?_ hz
  rw [frequently_nhdsWithin_iff]
  apply (accPt_iff_frequently.mp ha).mono
  rintro _ ⟨he,n,rfl⟩
  exact ⟨hh n,he⟩

end ANNS.ChapterIII.Kazama





