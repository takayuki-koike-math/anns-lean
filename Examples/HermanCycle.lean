import ANNSUedaBridge.HermanCycleLocal
open Set Filter Function Metric
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {θ D r R : ℝ} {p q : ℕ} {V : CircleDeg1Liftˣ} {F : ℂ → ℂ}
  {U : ℕ → CircleDeg1Liftˣ} {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}

example (a : BandLift V F R) (h : Irrational θ)
    (e : ∀ t : ℝ, 0 < t → ∃ i j, Loop F i j t) : ¬ RotationConjugate V θ :=
  no_rotation a h e

example (b : InteriorLimit f F R) (l : r < R) (s : r ≤ 2)
    (j : ∀ n, BandLift (U n) (f n) R)
    (u : ∀ᶠ n in atTop, Loop (f n) p q r) : Loop F p q r :=
  b.loop l s j u

example (s : Schedule θ D R ν) (b : InverseStep D) (p : 0 < r) (l : r+2 < R) :
    ∃ T J, BoundedLift T J (alpha θ 0) r ∧ ¬ RotationConjugate T (alpha θ 0) :=
  s.counterexample b p l

example (b : InverseStep D) (l : 1 ≤ D) (h : Irrational θ) (o : ¬ IsHerman θ)
    (p : 0 < r) (N : ℕ) :
    ∃ m ≥ N, ∃ T J, BoundedLift T J (alpha θ m) r ∧ ¬ RotationConjugate T (alpha θ m) :=
  b.late l h o p N

example (b : InverseStep D) (l : 1 ≤ D) (h : Irrational θ) :
    LocalObstruction θ ↔ ¬ IsBrjuno θ := b.local_obstruction l h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.Loop
#print axioms ANNS.ChapterIII.Dynamics.Herman.Loop.weaken
#print axioms ANNS.ChapterIII.Dynamics.Herman.loop_seed
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.iterate_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.Loop.base
#print axioms ANNS.ChapterIII.Dynamics.Herman.Loop.bounded_base
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.linear_chart
#print axioms ANNS.ChapterIII.Dynamics.Herman.Loop.rational
#print axioms ANNS.ChapterIII.Dynamics.Herman.no_rotation
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.bandLift
#print axioms ANNS.ChapterIII.Dynamics.Herman.rigid_bounded
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.trim
#print axioms ANNS.ChapterIII.Dynamics.Herman.digitNat
#print axioms ANNS.ChapterIII.Dynamics.Herman.digitNat_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.transfer
#print axioms ANNS.ChapterIII.Dynamics.Herman.labels
#print axioms ANNS.ChapterIII.Dynamics.Herman.label
#print axioms ANNS.ChapterIII.Dynamics.Herman.label_self
#print axioms ANNS.ChapterIII.Dynamics.Herman.label_next
#print axioms ANNS.ChapterIII.Dynamics.Herman.Hit
#print axioms ANNS.ChapterIII.Dynamics.Herman.Mark
#print axioms ANNS.ChapterIII.Dynamics.Herman.Transfers
#print axioms ANNS.ChapterIII.Dynamics.Herman.InverseStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.Transfers.mark
#print axioms ANNS.ChapterIII.Dynamics.Herman.Transfers.start
#print axioms ANNS.ChapterIII.Dynamics.Herman.Segment
#print axioms ANNS.ChapterIII.Dynamics.Herman.Schedule.endpoint
#print axioms ANNS.ChapterIII.Dynamics.Herman.Schedule.lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.Schedule.segment
#print axioms ANNS.ChapterIII.Dynamics.Herman.Schedule.family
#print axioms ANNS.ChapterIII.Dynamics.Herman.Schedule.obstruction
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit
#print axioms ANNS.ChapterIII.Dynamics.Herman.band_montel
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.sub
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.iterate
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.loop
#print axioms ANNS.ChapterIII.Dynamics.Herman.Schedule.limit
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.interior
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.real_limit
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.lift
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.powers
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.number
#print axioms ANNS.ChapterIII.Dynamics.Herman.motion_injective
#print axioms ANNS.ChapterIII.Dynamics.Herman.unit_of_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.InteriorLimit.bounded
#print axioms ANNS.ChapterIII.Dynamics.Herman.Schedule.counterexample
#print axioms ANNS.ChapterIII.Dynamics.Herman.InverseStep.late
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.add_int
#print axioms ANNS.ChapterIII.Dynamics.Herman.remove_integer
#print axioms ANNS.ChapterIII.Dynamics.Herman.InverseStep.wide_obstruction
#print axioms ANNS.ChapterIII.Dynamics.Herman.InverseStep.local_obstruction
