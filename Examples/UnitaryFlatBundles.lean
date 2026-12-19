import ANNS.ChapterIII.UnitaryFlatBundles

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory AlgebraicGeometry ANNS.ChapterIII ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry AnalyticGeometry SpaceBundle HolBundle Presentation TopologicalSpace

variable {R : LocRingSpC} {r : ℕ} {M : Modules.Mod R.space.toRingedSpace}

example (s : Flat.definition_2_123 R M r) : Modules.Rank M r ∧ 0 < r :=
  ⟨Flat.rank s, Flat.positive s⟩

example (s : Flat.definition_2_123 R M r) :
    Flat.definition_2_123 R (InternalHom.dual M) r :=
  Flat.dual s

#check Flat.reduced_iff
#check Flat.double_point
#check Flat.line_iff
#check flat_bundle_iff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (E : Object A r) (u : E.data.IsUnitaryFlat) (U : Opens X)

example (a : E.data.Inside U) : (u.metric.Θ U).val a = 0 := u.theta_zero a

example (v : E.data.MixedForm U) : u.metric.connection.D U (u.metric.connection.D U v) = 0 :=
  u.d_square U v
