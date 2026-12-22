module

public import ANNS.ChapterIII.SamuelLogAway

/-! # ANNS III.2.71–72. Algebraic consequences of an exceptional equation -/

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

/-- The algebraic data of a sequence of modifications at one stalk. -/
structure Passage (α : ℂ →+* A) (β : ℂ →+* B) (f : A →+* B)
    (I : Ideal A) (J : Ideal B) (ε : B) : Prop where
  scalar : ∀ z, f (α z) = β z
  localMap : IsLocalHom f
  lift : LogLift α β f ε
  saturated : Saturates (I.map f) J ε
  away : IsUnit ε → Function.Bijective f

namespace Passage

variable (p : Passage α β f I J ε)
include p

theorem inside : I.map f ≤ J :=
  fun x hx => (p.saturated x).mpr ⟨0,by simpa using hx⟩

theorem maps (h : x ∈ I) : f x ∈ J := p.inside (Ideal.mem_map_of_mem _ h)

theorem cancel : Cancels J ε := by
  intro z e
  obtain ⟨d,v⟩ := (p.saturated _).mp e
  exact (p.saturated _).mpr ⟨d+1,by rwa [pow_succ,mul_assoc]⟩

theorem bijective_ideal (h : IsUnit ε) : I.map f = J := by
  refine p.inside.antisymm ?_
  intro y hy
  obtain ⟨d,g⟩ := (p.saturated _).mp hy
  exact SurfaceDescent.cancel_unit (h.pow d) (by rwa [mul_comm])

theorem map_max [IsLocalRing A] [IsLocalRing B] (h : x ∈ maximalIdeal A) :
    f x ∈ maximalIdeal B := by
  let _ := p.localMap
  exact fun u => h ((isUnit_map_iff f x).mp u)

end Passage

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
