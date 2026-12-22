module

public import ANNS.ChapterIII.ToroidalLog

/-! # ANNS III.2.202. Multiplicative factors of automorphy, gauges and theta factors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

variable {Γ : Type} [AddCommGroup Γ] {p : Γ →+ E}

/-- A multiplicative holomorphic factor of automorphy on a translation cover. -/
structure Factor (p : Γ →+ E) where
  value : Γ → E → ℂ
  hol : ∀ k,HolUnit (value k)
  add : ∀ k l x,value (k+l) x = value k (x + p l) * value l x

def Summand.factor (s : Summand p) : Factor p where
  value k := Complex.exp ∘ s.value k
  hol k := Holomorphic.exp (s.hol k)
  add k l x := by simp only [comp_apply,s.add,Complex.exp_add]

abbrev Lin := E →L[ℂ] ℂ

def ThetaTerm (b : E → ℂ) : Prop :=
  ∃ (L : Lin) (c : ℂ), ∀ x,b x = Complex.exp (L x + c)

namespace Factor
variable (F G : Factor p)

def IsTheta : Prop := ∀ k,ThetaTerm (F.value k)

def Cobordant : Prop :=
  ∃ b : E → ℂ,HolUnit b ∧ ∀ k x,F.value k x * b x = b (x + p k) * G.value k x

def Linearizable : Prop := ∃ G : Factor p,G.IsTheta ∧ F.Cobordant G

@[simp] theorem zero (x : E) : F.value 0 x = 1 := by
  have h := F.add 0 0 x
  rw [zero_add,map_zero,add_zero] at h
  exact (mul_right_cancel₀ ((F.hol 0).2 x)
    (by rwa [one_mul] : 1 * F.value 0 x = F.value 0 x * F.value 0 x)).symm

theorem comm (k l : Γ) (x : E) :
    F.value k (x + p l) * F.value l x = F.value l (x + p k) * F.value k x := by
  rw [← F.add,add_comm,F.add]

def adjust (H : E → ℂ) (h : Holomorphic H) : Factor p where
  value k x := F.value k x * Complex.exp (H x - H (x + p k))
  hol k := ⟨fun x => ((F.hol k).1 x).mul ((h.sub (h.translated _)).exp.1 x),
    fun x => mul_ne_zero ((F.hol k).2 x) (Complex.exp_ne_zero _)⟩
  add k l x := by
    rw [F.add,map_add,add_comm (p k),← add_assoc x]
    simp only [Complex.exp_sub]
    field_simp

theorem cobordant_adjust (h : Holomorphic f) : F.Cobordant (F.adjust f h) := by
  refine ⟨_,h.exp,fun k x => ?_⟩
  simp only [comp_apply,adjust,Complex.exp_sub]
  field_simp

theorem linearizable_iff : F.Linearizable ↔
    ∃ (H : E → ℂ) (h : Holomorphic H),(F.adjust H h).IsTheta := by
  constructor
  · rintro ⟨G,hG,b,hb,e⟩
    obtain ⟨H,h,hH⟩ := hb.logarithm
    refine ⟨H,h,fun k => ?_⟩
    have he : (F.adjust H h).value k = G.value k := by
      ext1 x
      change _ * Complex.exp (_ - _) = _
      rw [Complex.exp_sub,hH,hH,← mul_div_assoc,e,mul_comm (b _),mul_div_cancel_right₀ _ (hb.2 _)]
    rw [he]
    exact hG k
  rintro ⟨H,h,i⟩
  exact ⟨_,i,F.cobordant_adjust h⟩

theorem summand_adjust (s : Summand p) (h : Holomorphic f) (k : Γ) (x : E) :
    (s.factor.adjust f h).value k x = Complex.exp ((s.adjust f h).value k x) := by
  simp only [adjust,Summand.factor,Summand.adjust,comp_apply,← Complex.exp_add]
  congr 1
  abel
end Factor

end ANNS.ChapterIII.Kazama.Toroidal
