module

public import ANNS.ChapterIII.MarkedLogLift

/-! # ANNS III.2.71–72. Lifting vector fields in a coordinate chart with arbitrarily many normal variables -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable {s w : B} {J E : Ideal B}

variable [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B]
variable {u : ι → A} {v : ι → B} {c : ι → ℂ}

theorem coordinate_lift (hc : Coeff α) (he : ∀ z, f (α z) = β z)
    (gen : maximalIdeal A = Ideal.span (range fun i => u i - α (c i)))
    (hf : ∀ i, f (u i - α (c i)) ∈ maximalIdeal B)
    (free : ∀ w : ι → B, ∃ g : FieldDer β, ∀ i, g (v i) = w i)
    (j : ι) (hs : v j ∈ nonZeroDivisors B)
    (pivot : f (u j) = v j)
    (forms : ∀ i, f (u i) = v i ∨ f (u i) = v i * v j) :
    LogLift α β f (v j) := by
  refine ⟨hs,fun d => ?_⟩
  let a i := f (d (u i))
  let w (i : ι) := if f (u i) = v i then v j * a i else a i - v i * a j
  obtain ⟨g,hg⟩ := free w
  have key : g (v j) = v j * a j := by rw [hg]; exact ite_eq_left pivot
  refine ⟨g,⟨a j,key⟩,?_⟩
  have coord (i : ι) : g (f (u i)) = v j * a i := by
    by_cases e : f (u i) = v i
    · rw [e,hg]
      exact ite_eq_left e
    rw [(forms i).resolve_left e,g.mul,key,hg,show w i = _ from ite_eq_right e]
    ring
  have e : (fun b => g (f b)) = (fun b => v j * f (d b)) := by
    apply maps_unique (AlongMap.pre g he) ((AlongMap.post f d).scale _) hc gen hf
    intro i
    have aux {C : Type} [CommRing C] {γ : ℂ →+* C} (D : FieldDer γ) (x : C) (z : ℂ) :
        D (x - γ z) = D x := by
      have b := D.add (x - γ z) (γ z)
      rw [sub_add_cancel,D.constant,add_zero] at b
      exact b.symm
    rw [map_sub,he,aux,aux]
    exact coord i
  exact fun x => congrFun e x

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
