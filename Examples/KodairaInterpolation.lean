import ANNS.ChapterIII.KodairaInterpolation

noncomputable section

open TopologicalSpace ANNS.ChapterIII ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterII.Ringed.Descent.Frame
open ComplexGeometry HolBundle HolBundle.Presentation Hodge
open PointBlowup Multiplier KodairaEmbedding Set

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ}
    (M : HolBundle.Object A 1) (J : DefiningIdeal A.object)
    {x y : X} {T U : Opens X} (e : M.data.Frame T) (f : M.data.Frame U)

example [T1Space X] (hne : x ≠ y) (hx : x ∈ T) (hy : y ∈ U) (hs : J.support ⊆ {x,y})
    (ha : J.atPoint x = KodairaEmbedding.maximal A x)
    (hb : J.atPoint y = KodairaEmbedding.maximal A y)
    (h : H1Zero (J.tensorWith M.sheaf)) :
    ∃ t : sec M.sheaf ⊤, value M e hx t = 0 ∧ value M f hy t = 1 := by
  obtain ⟨t,ht⟩ := formula_191_pair J M hne e f hx hy hs ha hb h (0,1)
  exact ⟨t,congrArg Prod.fst ht,congrArg Prod.snd ht⟩

example [T1Space X] (hx : x ∈ T) (hs : J.support ⊆ {x})
    (ha : J.atPoint x = KodairaEmbedding.maximal A x ^ 2)
    (h : H1Zero (J.tensorWith M.sheaf)) (w : LocalRing A.object x) :
    ∃ t : sec M.sheaf ⊤, coefficient M e hx t 0 - w ∈ KodairaEmbedding.maximal A x ^ 2 := by
  obtain ⟨t,ht⟩ := formula_191_jet J M e hx hs ha h (Ideal.Quotient.mk _ w)
  exact ⟨t,Ideal.Quotient.eq.mp ht⟩

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
    {b : A.Pure n} (g : Fundamental.Metric b)
    {σ : (adjointTwist b M).data.SingularMetric} {a : ℕ → (adjointTwist b M).data.Metric}

example {l : ℕ} (c : Center A x l) (hx : x ∈ T)
    (hg : g.Kahler) (ha : IncreasesTo g a σ)
    (hk : ∀ j,SmoothCurvatureLower g (a j) (fun _ => 1))
    (h : ∀ z ≠ x,ContinuousAt σ.correction z) (hp : LogPole c 1 σ.correction) :
    Function.Surjective (fun t : sec M.sheaf ⊤ =>
      Ideal.Quotient.mk (KodairaEmbedding.maximal A x ^ 2) (coefficient M e hx t 0)) :=
  jet_of_poles g M _ (adjointIso b M) hg ha hk c e hx h hp
