module

public import ANNS.ChapterIII.SamuelSaturateRaw

/-! # ANNS III.2.71–72. Keeping a given multiple of an element of the saturation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {p : σ → Multiset ι} {z : σ → A}
variable {o : MonomialOrder ι}
variable {Z : Positions (w.diagram o I) k → A}
variable [IsLocalRing B]
variable {G : Positions (w.diagram o I) k → Multiset ι → B}
variable {T : Transport β ι}

omit [IsNoetherianRing A] [IsLocalRing B] in
theorem Lifts.preserves (h : Lifts w f ε T) (n : ℕ) :
    Preserves T (Ideal.span {ε^n}) := by
  intro i b e
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp e
  apply Ideal.mem_span_singleton.mpr
  rw [FieldDer.mul,h.power]
  exact ⟨T.dir i c + c * (n * T.rate i),by ring⟩

theorem Dilated.finite_rows (a₀ : Dilated w β f I J ε o k Z G)
    (e : ε^n * b ∈ I.map f) (d : ℕ) :
    ∃ g ∈ approx (maximalIdeal B) (pool G), g 0 = ε^n * b ∧
      ∀ t : Multiset ι, t.card ≤ d → ε^n ∣ g t := by
  obtain ⟨x,q,z⟩ := raw_constant w ε e
  obtain ⟨T,h⟩ := lifts a₀.passage.lift w
  have v : ∀ i j, T.act i (raw w I f ε j) = 0 := fun i j => h.scaled_act i j.val
  have a : x 0 ∈ Ideal.span {ε^n} := Ideal.mem_span_singleton.mpr ⟨b,z⟩
  obtain ⟨g,r,u,t⟩ := Transport.finite_rows v (h.preserves n) q a d
  exact ⟨g,a₀.raw_le r,u.trans z,fun i l => Ideal.mem_span_singleton.mp (t i l)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
