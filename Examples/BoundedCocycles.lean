import ANNS.ChapterII.CechLimitCocycles

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open OrderedCech OrderedCech.Comparison OrderedCech.Comparison.FrechetCech
open Sequence

variable {X : TopCat.{0}} {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ i, Along.Smaller (P (i+1)) (P i)) (q : ℕ)
    (hf : ∀ i, FrechetIntersections F (P i).family)
    (ht : ∀ i, T2Space (term P q i)) (hd : ∀ i, FiniteDimensional ℂ (term P q i))
    [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)

include hf ht hd in
example (A : Set (Center P h q hZ hc)) (ha : Bornology.IsVonNBounded ℂ A) :
    ∃ (i : ℕ) (B : Set (Zc F (P i).family q)), Bornology.IsVonNBounded ℂ B ∧
      (centerIn P h q hZ hc i ∘ (Bc F (P i).family q).mkQ) '' B = A :=
  (bounded_cocycles P h q hf ht hd hZ hc A).mp ha

include hf ht hd in
example : T2Space (Center P h q hZ hc) :=
  (image_presentation P h q hZ hc hf ht hd).separated
