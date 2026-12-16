import ANNS.ChapterII.CechLerayRecovery

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : TopCat.{u}} {F : AbSheaf X} {ι κ : Type u} {U : ι → Opens X}
    {V : κ → Opens X} (r : Refinement U V) (hl : Leray F U) (hv : iSup V = ⊤)

-- Exercise II.3(iv). The commutative square in the Appendix is automatic.
example (q : ℕ) (hu : iSup U = ⊤) (h : Function.Injective (kappa F q hu)) :
    Function.Injective (pullH F.obj q r) :=
  exercise_II_3_iv_canonical hu hv r h

-- In degree one refinement from a Leray cover is actually bijective.
include hl hv in
example : Function.Bijective (pullH F.obj 1 r) :=
  refinement_bijective_one r hl hv

-- In every degree the second summand measures failure of surjectivity.
example (q : ℕ) (x : Hc F U q) :
    refinedSummands r hl hv q (onH F.obj r q x) = (x,0) :=
  refinedSummands_pull r hl hv x
