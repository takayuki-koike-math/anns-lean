module

public import ANNS.ChapterIII.SamuelDilationBand

/-! # ANNS III.2.71–72. Dilation of the source and of each shifted pivot column -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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

/-- A system of normalized columns and its integral transform. -/
structure Dilated (w : Axes α ι) (β : ℂ →+* B) (f : A →+* B) (I : Ideal A)
    (J : Ideal B) (ε : B) (o : MonomialOrder ι) (k : ℕ)
    (Z : Positions (w.diagram o I) k → A)
    (G : Positions (w.diagram o I) k → Multiset ι → B) : Prop where
  base : PivotData w I o k Z
  passage : Passage α β f I J ε
  nonunit : ¬ IsUnit ε
  div : ∀ j, Divided f ε (slot j).card (w.normalized slot Z j) (G j)
  weight : ∀ j, Weight (maximalIdeal B) (slot j).card (G j)

theorem Passage.dilated (a₁ : Passage α β f I J ε) (u : ¬ IsUnit ε)
    (v : Window ι (profile α I) k)
    (q : Threshold w I (profile α I) k f ε (maximalIdeal B)) (o : MonomialOrder ι) :
    ∃ Z G, Dilated w β f I J ε o k Z G := by
  obtain ⟨Z,h⟩ := w.pivot_data o v
  obtain ⟨G,t,e⟩ := h.square.quotient q
  exact ⟨Z,G,h,a₁,u,t,e⟩

namespace Dilated

variable (a₀ : Dilated w β f I J ε o k Z G)
include a₀

theorem delta (i j : Positions (w.diagram o I) k) :
    G j (slot i) = if i = j then 1 else 0 :=
  a₀.base.square.divided_slot a₀.passage j (a₀.div j) i

theorem source {x : Multiset ι → A} (h : x ∈ w.source I) :
    dilation f ε x ∈ approx (maximalIdeal B) (band G ε k) :=
  dilate_approx (fun _ e => a₀.passage.map_max e) (dilate_band a₀.div) (a₀.base.source h)

theorem scaled_mem (h : a ∈ I) :
    scaled w f ε a ∈ approx (maximalIdeal B) (pool G) :=
  approx_mono _ (band_le G ε k) (a₀.source (w.series_mem h))

theorem shifted (i : Positions (w.diagram o I) k) (t : Multiset ι) :
    ε^((slot i).card+t.card) • push t (G i) ∈ approx (maximalIdeal B) (band G ε k) := by
  rw [← (a₀.div i).shift]
  exact a₀.source (w.push_mem (a₀.base.square.normalized_source i) _)

end Dilated

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
