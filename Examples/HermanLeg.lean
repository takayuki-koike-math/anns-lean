import ANNSUedaBridge.HermanLegGeometry
open Set
open ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {A D t s r u : ℝ} {F G K : ℂ → ℂ} {p q : ℕ} {V W : CircleDeg1Liftˣ}

example (a : OrbitReturn F G K t u)
    (b : BandLift V F s) (c : BandLift W G r) (l : t ≤ s) (j : u ≤ r)
    (h : Loop F p q t) (y : 0 < p) : Loop G q p u := a.loop b c l j h y

example (c : OrbitChart A (raiseLift A F) G K)
    (a : BoundedLift V F (Int.fract A) s) (l : 2 ≤ s)
    (b : BandLift W G r) (u : 3 ≤ r) (v : 0 < t) (e : t < 2) (h : Loop F p q t) :
    Loop G q (p + digitNat A * q) (shrink A * t) := c.transfer a l b u v e h

example (b : ChartStep D) (h : 3 ≤ D) : InverseStep D := b.inverse h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.Leg
#print axioms ANNS.ChapterIII.Dynamics.Herman.Leg.nil
#print axioms ANNS.ChapterIII.Dynamics.Herman.Leg.single
#print axioms ANNS.ChapterIII.Dynamics.Herman.Leg.append
#print axioms ANNS.ChapterIII.Dynamics.Herman.Leg.translate
#print axioms ANNS.ChapterIII.Dynamics.Herman.withinUnit
#print axioms ANNS.ChapterIII.Dynamics.Herman.reduceUnit
#print axioms ANNS.ChapterIII.Dynamics.Herman.reduceUnit_unit
#print axioms ANNS.ChapterIII.Dynamics.Herman.reduceUnit_band
#print axioms ANNS.ChapterIII.Dynamics.Herman.reduceUnit_add
#print axioms ANNS.ChapterIII.Dynamics.Herman.reduceUnit_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.reduce
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.reduce_map
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitReturn
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitReturn.one_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitReturn.iterate
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitReturn.loop
#print axioms ANNS.ChapterIII.Dynamics.Herman.raiseLift
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.raise
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.raised_iterate
#print axioms ANNS.ChapterIII.Dynamics.Herman.Loop.raised
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart.start
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart.beginAt
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart.limits
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart.horizontal
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart.wrap
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart.returns
#print axioms ANNS.ChapterIII.Dynamics.Herman.shrink_mul_lt_three
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart.transfer
#print axioms ANNS.ChapterIII.Dynamics.Herman.OrbitChart.transfers
#print axioms ANNS.ChapterIII.Dynamics.Herman.ChartStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.ChartStep.inverse
