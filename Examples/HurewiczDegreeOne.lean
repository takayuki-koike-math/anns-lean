module

import ANNS.ChapterI.HurewiczNaturality

/-! I.7.12. Hurewicz in degree one, using mathlib integral homology. -/

noncomputable section
open ANNS

open ANNS.AlgebraicTopology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (x : X)
example (f : C(X,Y)) (g : Pi1 X x) :
    (Hurewicz.homologyMap f).hom (Hurewicz.map x g).toAdd =
      (Hurewicz.map (f x) (induced f x g)).toAdd := Hurewicz.naturality f g
variable [PathConnectedSpace X]
example : Function.Surjective (Hurewicz.map x) := Hurewicz.map_surjective x
example : (Hurewicz.map x).ker = commutator (Pi1 X x) := Hurewicz.map_ker x
example : Group.Abelianization (Pi1 X x) ≃* Multiplicative (IntegralSingularHomology X 1) :=
  Hurewicz.abelianizationEquiv x
