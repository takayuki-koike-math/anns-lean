module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic

/-! # An explicit non-finitely-generated ideal in O(C), Exercise I.7

The Appendix uses sin(πz) with finitely many zeros removed. Here a single
removable zero suffices: sinc(π(z-n)) is one at n and zero at all other integers.
The ideal consists of entire functions supported at finitely many integers.
The general open-domain theorem is proved in HolomorphicNonNoetherian.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Complex
open scoped Topology

namespace ANNS.EntireNonNoetherian

def entireRing : Subring (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  zero_mem' := differentiable_const _
  one_mem' := differentiable_const _
  add_mem' := fun hf hg ↦ hf.add hg
  mul_mem' := fun hf hg ↦ hf.mul hg
  neg_mem' := fun hf ↦ hf.neg

abbrev Entire := entireRing

def evaluation (n : ℤ) : Entire →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) (n : ℂ)).comp entireRing.subtype

def cardinal (n : ℤ) : Entire :=
  ⟨fun z ↦ dslope Complex.sin 0 ((Real.pi : ℂ)*(z-n)),by
    have hd : Differentiable ℂ (dslope Complex.sin 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope (s := univ) (by simp)).mpr
        Complex.differentiable_sin.differentiableOn
    exact hd.comp (differentiable_const _ |>.mul (differentiable_id.sub_const _))⟩

theorem cardinal_self (n : ℤ) : evaluation n (cardinal n)=1 := by
  change dslope Complex.sin 0 ((Real.pi : ℂ)*((n : ℂ)-n))=1
  simp [dslope_same,Complex.deriv_sin]

theorem cardinal_other {n m : ℤ} (hne : m ≠ n) : evaluation m (cardinal n)=0 := by
  change dslope Complex.sin 0 ((Real.pi : ℂ)*((m : ℂ)-n))=0
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : (Real.pi : ℂ)*((m : ℂ)-n) ≠ 0 := by
    apply mul_ne_zero hp
    exact sub_ne_zero.mpr (by exact_mod_cast hne)
  rw [dslope_of_ne _ hz,slope_def_field,Complex.sin_zero,sub_zero,sub_zero]
  have hs : Complex.sin ((Real.pi : ℂ)*((m : ℂ)-n))=0 := by
    rw [show (Real.pi : ℂ)*((m : ℂ)-n) = ((m-n : ℤ) : ℂ)*Real.pi by push_cast; ring]
    exact Complex.sin_int_mul_pi (m-n)
  rw [hs,zero_div]

def integerSupport (f : Entire) : Set ℤ := {n | evaluation n f ≠ 0}

/-- The explicit Appendix ideal I∞ in the actual ring of entire functions. -/
def finiteIntegerSupport : Ideal Entire where
  carrier := {f | (integerSupport f).Finite}
  zero_mem' := by simp [integerSupport]
  add_mem' := by
    intro f g hf hg
    apply (hf.union hg).subset
    intro n hn
    by_contra h
    simp only [mem_union,not_or,integerSupport,mem_ofPred_eq,not_not] at h
    exact hn (by simp [map_add,h.1,h.2])
  smul_mem' := by
    intro r f hf
    apply hf.subset
    intro n hn h
    apply hn
    change evaluation n (r*f)=0
    rw [map_mul,h,mul_zero]

theorem cardinal_mem (n : ℤ) : cardinal n ∈ finiteIntegerSupport := by
  apply (Set.finite_singleton n).subset
  intro m hm
  by_contra hn
  exact hm (cardinal_other hn)

theorem not_finitely_generated : ¬ finiteIntegerSupport.FG := by
  classical
  rintro ⟨s,hs⟩
  have hsf (f : Entire) (hf : f ∈ s) : f ∈ finiteIntegerSupport := by
    rw [← hs]
    exact Ideal.subset_span hf
  let Z : Set ℤ := ⋃ f ∈ (s : Set Entire),integerSupport f
  have hZ : Z.Finite := s.finite_toSet.biUnion (fun f hf ↦ hsf f hf)
  obtain ⟨n,hn⟩ := hZ.exists_notMem
  have hk : finiteIntegerSupport ≤ RingHom.ker (evaluation n) := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro f hf
    change evaluation n f=0
    by_contra he
    apply hn
    exact mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,he⟩⟩
  have hzero : evaluation n (cardinal n)=0 := hk (cardinal_mem n)
  rw [cardinal_self] at hzero
  exact one_ne_zero hzero

theorem not_noetherian : ¬ IsNoetherianRing Entire := by
  intro h
  let := h
  exact not_finitely_generated (IsNoetherian.noetherian _)

end ANNS.EntireNonNoetherian
