module

public import ANNS.ChapterI.CechCochains
public import ANNS.ChapterI.IntegralNonnegativeCohomologyMaps

/-! # The literal unrestricted Cech quotient with every abelian coefficient group -/

@[expose] public section
noncomputable section

namespace ANNS.Integral.CechComplexCoefficients

variable {X κ : Type*} (U : κ → Set X) (F : Type*) [AddCommGroup F]

abbrev differential (q : ℕ) := CechCochains.coboundary U F q

theorem differential_apply (q : ℕ) (c : CechCochains.Cochain U F q) (t : CechCochains.Tuple U (q+1)) :
    differential U F q c t=∑ i : Fin (q+2),(-1 : ℤ)^i.val • c (CechCochains.omitIndex U i t) :=
  CechCochains.coboundary_apply U F q c t

theorem differential_square (q : ℕ) (c : CechCochains.Cochain U F q) :
    differential U F (q+1) (differential U F q c)=0 :=
  CechCochains.coboundary_coboundary U F q c

abbrev Cohomology (q : ℕ) :=
  NonnegativeCohomology.Cohomology (differential U F) (differential_square U F) q

end ANNS.Integral.CechComplexCoefficients
