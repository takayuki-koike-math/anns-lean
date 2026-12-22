module

public import ANNS.ChapterIII.SamuelPivotSelect

/-! # ANNS III.2.71–72. Only unshifted pivots and terms above the cutoff are needed before scaling -/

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

/-- A pivot square through the chosen degree, with the residue normalization
and a bound for the vertices of the whole diagram. -/
structure PivotData (w : Axes α ι) (I : Ideal A) (o : MonomialOrder ι) (k : ℕ)
    (Z : Positions (w.diagram o I) k → A) : Prop where
  square : Square w I (profile α I) k slot Z
  entries : ∀ i j, w.entry (slot i) (Z j) = if i = j then 1 else 0
  small : SmallSlots (w.diagram o I) k

theorem Axes.pivot_data (w : Axes α ι) (o : MonomialOrder ι)
    (e : Window ι (profile α I) k) : ∃ Z, PivotData w I o k Z := by
  obtain ⟨Z,a,b⟩ := w.square (I := I) (k := k) (H := profile α I) o (fun _ _ => rfl)
  exact ⟨Z,a,b,w.slots o e⟩

namespace PivotData

variable (a₀ : PivotData w I o k Z)
include a₀

theorem leading (j : Positions (w.diagram o I) k) : w.Leading o (slot j) (Z j) :=
  w.normalized_leads o (a₀.square.inside j) (fun t => a₀.entries t j)

theorem source :
    w.source I ≤ approx (maximalIdeal A) (shiftSpan (w.normalized slot Z) (chosen slot k)) := by
  apply w.source_approx_shifts o
  intro s hs
  obtain ⟨j,t,e,q⟩ := a₀.small.pick hs
  refine ⟨_,t,_,a₀.square.inside j,a₀.leading j,e,?_⟩
  have b := a₀.square.push_diff a₀.entries j t
  exact (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left (shift_mem _ j t q))).mp
    (Submodule.mem_sup_right b)

end PivotData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
