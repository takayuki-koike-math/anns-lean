module

public import ANNS.ChapterIII.SamuelTransportCancel

/-! # ANNS III.2.71–72. Scaled Taylor columns from logarithmically lifted derivations -/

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
variable {w : Transport β ι}

variable [IsLocalRing A] [Fintype ι] {a₀ : Axes α ι}

structure Lifts (a₀ : Axes α ι) (f : A →+* B) (ε : B) (w : Transport β ι) : Prop where
  rate : ∀ i, w.dir i ε = ε * w.rate i
  apply : ∀ i z, w.dir i (f z) = ε * f (a₀.dir i z)

theorem lifts (h : LogLift α β f ε) (a₀ : Axes α ι) : ∃ w : Transport β ι, Lifts a₀ f ε w := by
  choose d l t using fun i => h.lift (a₀.dir i)
  choose r g using l
  exact ⟨⟨d,r⟩,g,t⟩

variable [IsNoetherianRing A]

def scaled (a₀ : Axes α ι) (f : A →+* B) (ε : B) (a : A) (s : Multiset ι) :=
  ε^s.card * f (a₀.op s a)

namespace Lifts

variable (h : Lifts a₀ f ε w)
include h

omit [IsNoetherianRing A] in
theorem power (i : ι) (k : ℕ) : w.dir i (ε^k) = k * w.rate i * ε^k := by
  cases k with
  | zero => simp [FieldDer.one]
  | succ k =>
    rw [FieldDer.pow,h.rate,pow_succ]
    ring

theorem scaled_act (i : ι) (a : A) : w.act i (scaled a₀ f ε a) = 0 := by
  funext s
  simp only [Transport.act,scaled,Multiset.card_cons,Axes.step,FieldDer.mul,
    h.apply,h.power,pow_succ,Pi.zero_apply]
  ring

theorem scaled_mem (t : f a ∈ J) : scaled a₀ f ε a ∈ w.space J := by
  refine Transport.horizontal ?_ (fun i => h.scaled_act i a)
  simpa only [scaled,Multiset.card_zero,pow_zero,Axes.empty,one_mul] using t

end Lifts

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
