import ANNS.ChapterIII.SerreWithSupports

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory ANNS.ChapterIII ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry HolBundle Presentation Hodge Dolbeault FormTopology
open ANNS.NonnegativeCohomology


open DolbeaultQuotient
variable {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Atlas X} {n r p q : ℕ}
    {b : A.Pure n} (g : Fundamental.Metric b) (E : Object A r)
    (C : Cover E.data) (D : Cover (Dual.bundle E.data).data) (L : CompactExhaustion X)

-- Both sides use the actual quotient topologies, even without separation.
example (x : C.topDol p q) (y : D.topDolC (n-p) (n-q) L) :
    (Partners.evaluation E.data).iotaC g C D L p q (n-p) (n-q) x y = (Partners.evaluation E.data).iota g C D L p q (n-p) (n-q) y x :=
  (Partners.evaluation E.data).iotaC_apply g C D L x y

example : Continuous ((Partners.evaluation E.data).iotaC g C D L p q (n-p) (n-q)) :=
  (Partners.evaluation E.data).continuous_iotaC g C D L _ _ _ _

example (j : ℕ) :
    ExactPrimal (D.dCompact p L) (D.sqCompact p L) j ↔ T2Space (D.topDolC p j L) :=
  D.supported_criterion p j L

example (hs : Function.Bijective ((Partners.evaluation E.data).supportedCurrent g C p q (n-p) (n-q))) :
    Function.Bijective ((Partners.evaluation E.data).iota g C D L p q (n-p) (n-q)) ↔ T2Space (C.topDol p (q+1)) :=
  (Partners.evaluation E.data).iota_iff_next g C D L hs

variable [CompactSpace X]

example (hp : p ≤ n) (hq : q ≤ n) :
    D.topDolC (n-p) (n-q) L ≃L[ℂ] StrongDual ℂ (C.topDol p q) :=
  (Partners.evaluation E.data).iotaCompact g C D L (Nat.add_sub_of_le hp) (Nat.add_sub_of_le hq)

example (hp : p ≤ n) (hq : q ≤ n) :
    Function.Bijective ((Partners.evaluation E.data).ordinaryCurrent g D L p q (n-p) (n-q)) :=
  (Partners.evaluation E.data).ordinaryCurrent_bijective g C D L (Nat.add_sub_of_le hp) (Nat.add_sub_of_le hq)
