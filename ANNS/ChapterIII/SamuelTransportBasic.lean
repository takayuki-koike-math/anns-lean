module

public import ANNS.ChapterIII.SamuelMinorLower

/-! # ANNS III.2.71–72. Differential transport of scaled Taylor coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}

/-- A family of infinitesimal lifts and their logarithmic derivatives. -/
structure Transport (β : ℂ →+* B) (ι : Type) where
  dir : ι → FieldDer β
  rate : ι → B

namespace Transport
variable (w : Transport β ι)

/-- The correction for scaling every derivative by its own degree. -/
def act (i : ι) (g : Multiset ι → B) (s : Multiset ι) :=
  g (i ::ₘ s) + (s.card : B) * w.rate i * g s - w.dir i (g s)

theorem act_zero (i : ι) : w.act i 0 = 0 := by
  funext s
  simp [act,FieldDer.zero]

theorem act_add (i : ι) (g₁ g₂ : Multiset ι → B) :
    w.act i (g₁+g₂) = w.act i g₁ + w.act i g₂ := by
  funext s
  simp only [act,Pi.add_apply,FieldDer.add]
  ring

theorem act_mul (i : ι) (b : B) (g : Multiset ι → B) :
    w.act i (b • g) = b • w.act i g - w.dir i b • g := by
  funext s
  simp only [act,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,FieldDer.mul]
  ring

theorem act_const (i : ι) (z : ℂ) (g : Multiset ι → B) :
    w.act i (β z • g) = β z • w.act i g := by
  rw [w.act_mul,FieldDer.constant,zero_smul,sub_zero]

/-- Successive evaluations of the corrected operators stay in the target ideal. -/
def through (J : Ideal B) : ℕ → (Multiset ι → B) → Prop
  | 0, g => g 0 ∈ J
  | k+1, g => g 0 ∈ J ∧ ∀ i, through J k (w.act i g)

def good (J : Ideal B) (g : Multiset ι → B) : Prop := ∀ k, w.through J k g

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
