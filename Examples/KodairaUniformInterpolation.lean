import ANNS.ChapterIII.KodairaUniformInterpolation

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

variable [T2Space X] [CompactSpace X] (h : M.data.Metric) (hp : h.IsPositive)
include hp

example : ∃ m₀ : ℕ,∀ m ≥ m₀,∀ x y : X,x ≠ y →
    ∀ {T U : Opens X} (e : (HolBundle.Line.power M m).data.Frame T)
      (f : (HolBundle.Line.power M m).data.Frame U) (hx : x ∈ T) (hy : y ∈ U),
    ∃ t : sec (HolBundle.Line.power M m).sheaf ⊤,
      value (HolBundle.Line.power M m) e hx t = 0 ∧ value (HolBundle.Line.power M m) f hy t = 1 := by
  obtain ⟨m₀,hm⟩ := formula_191 M h hp
  refine ⟨m₀,fun m k _ _ ne _ _ e f hx hy => ?_⟩
  obtain ⟨t,ht⟩ := (hm m k).pair ne e f hx hy (0,1)
  exact ⟨t,congrArg Prod.fst ht,congrArg Prod.snd ht⟩

example : ∃ m₀ : ℕ,∀ m ≥ m₀,∀ (x : X) {T : Opens X}
    (e : (HolBundle.Line.power M m).data.Frame T) (hx : x ∈ T)
    (w : LocalRing A.object x),∃ t : sec (HolBundle.Line.power M m).sheaf ⊤,
    coefficient (HolBundle.Line.power M m) e hx t 0 - w ∈ KodairaEmbedding.maximal A x ^ 2 := by
  obtain ⟨m₀,hm⟩ := formula_191 M h hp
  refine ⟨m₀,fun m k _ _ e hx w => ?_⟩
  obtain ⟨t,ht⟩ := (hm m k).jet e hx (Ideal.Quotient.mk _ w)
  exact ⟨t,Ideal.Quotient.eq.mp ht⟩
