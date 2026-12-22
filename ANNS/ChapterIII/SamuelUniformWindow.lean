module

public import ANNS.ChapterIII.SamuelUniformAnalytic

/-! # ANNS III.2.71–72. Increasing the stopping degree without losing the comparison properties -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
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

variable [Fintype ι]

theorem Window.enlarge (a₀ : Window ι H k) (l : k ≤ n) : Window ι H n where
  positive := a₀.positive.trans l
  compare := fun D h t => a₀.compare D h fun i hi => t i (hi.trans l)
  small := fun D h s v => (a₀.small D h s v).trans l

omit [Fintype ι] in
theorem AtLeast.equal (a₀ : AtLeast H H₁) (b₀ : H ≤ H₁) : H = H₁ :=
  toLex.injective (le_antisymm (AtLeast.pointwise b₀) a₀)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
