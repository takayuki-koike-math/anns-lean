import ANNSUedaBridge.AffineTheorem

set_option autoImplicit false
open Set Filter Function TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.Plurisubharmonic
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterV.Affine
open scoped Topology ContDiff

noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] {A : Atlas X} {B : Atlas Y}
    {J : Type} {L : HolBundle.Object A 1} {D : Presentation B J L}
    {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    (ht : LinearPart.Torsion L) (hn : ¬ D.HasSection)

-- All three assertions for the given affine coordinates, from integral torsion.
example : D.Conclusion n :=
  theorem_4_10 g hg ht hn

-- (i) The estimate uses a common constant on each finite shrinking.
example (S : D.Panels) :
    ∃ f : Y → ℝ, Continuous f ∧ B.PshOn (Plane.ofReal f) univ ∧
      (∀ c : ℝ, IsCompact {y | f y ≤ c}) ∧
      (∃ K : Set Y, IsCompact K ∧ B.RealCOn ∞ f Kᶜ) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ i : S.Index, ∀ y : Y, D.π y ∈ closure (S.patch i : Set X) →
        let w := D.w (S.tag i) y
        c ≤ f y ∨ c ≤ ‖w‖ → w ≠ 0 ∧ ‖w⁻¹‖⁻¹ / c ≤ f y ∧ f y ≤ c * ‖w⁻¹‖⁻¹ := by
  obtain ⟨f,hf⟩ := (theorem_4_10 g hg ht hn).exhaustion
  exact ⟨f,hf.continuous,hf.psh,hf.proper,hf.smooth,hf.order S⟩

-- (ii) Values may include minus infinity.
example {C : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C]
    {e : Y → C} (he : Topology.IsEmbedding e)
    {V : Set C} (ho : IsOpen V) (hz : (range e)ᶜ ⊆ V)
    {u : Y → WithBot ℝ} (hu : B.PshOn u (e ⁻¹' V)) (hs : D.BelowFirst u) :
    ∃ W : Set C, IsOpen W ∧ (range e)ᶜ ⊆ W ∧ W ⊆ V ∧
      ∃ m : WithBot ℝ, ∀ y, e y ∈ W → u y = m :=
  (theorem_4_10 g hg ht hn).rigid he ho hz hu hs

-- (iii) Curve case and higher-dimensional case.
example (h : n = 1) :
    (∃ f, D.Exhaustion f ∧ B.RealCOn ∞ f univ ∧ B.StrictPshOn (Plane.ofReal f) univ) ∧
      SteinSpace B.object :=
  (theorem_4_10 g hg ht hn).curve h

example (h : 2 ≤ n) (u : Y → ℝ) : ¬B.StrictPshOn (Plane.ofReal u) univ :=
  fun hs => (theorem_4_10 g hg ht hn).high h ⟨u,hs⟩
end

#print axioms ANNS.ChapterV.Affine.Bundle
#print axioms ANNS.ChapterV.Affine.Bundle.w
#print axioms ANNS.ChapterV.Affine.Bundle.put
#print axioms ANNS.ChapterV.Affine.Bundle.covers
#print axioms ANNS.ChapterV.Affine.Bundle.member
#print axioms ANNS.ChapterV.Affine.Bundle.proj
#print axioms ANNS.ChapterV.Affine.Bundle.coord
#print axioms ANNS.ChapterV.Affine.Bundle.recover
#print axioms ANNS.ChapterV.Affine.Bundle.surj
#print axioms ANNS.ChapterV.Affine.Bundle.transition
#print axioms ANNS.ChapterV.Affine.Bundle.lift
#print axioms ANNS.ChapterV.Affine.Bundle.translation
#print axioms ANNS.ChapterV.Affine.Bundle.cocycle
#print axioms ANNS.ChapterV.Affine.Bundle.primitive
#print axioms ANNS.ChapterV.Affine.Gauge
#print axioms ANNS.ChapterV.Affine.Bundle.gauge
#print axioms ANNS.ChapterV.Affine.Gauge.q
#print axioms ANNS.ChapterV.Affine.Gauge.ψ
#print axioms ANNS.ChapterV.Affine.Gauge.overlap
#print axioms ANNS.ChapterV.Affine.Gauge.local_value
#print axioms ANNS.ChapterV.Affine.Gauge.coord_value
#print axioms ANNS.ChapterV.Affine.Gauge.local_eq
#print axioms ANNS.ChapterV.Affine.Gauge.pluri
#print axioms ANNS.ChapterV.Affine.Gauge.continuous
#print axioms ANNS.ChapterV.Affine.Gauge.nonneg
#print axioms ANNS.ChapterV.Affine.Gauge.onto
#print axioms ANNS.ChapterV.Affine.Gauge.unique
#print axioms ANNS.ChapterV.Affine.Gauge.center
#print axioms ANNS.ChapterV.Affine.Gauge.proj
#print axioms ANNS.ChapterV.Affine.Gauge.zero
#print axioms ANNS.ChapterV.Affine.Gauge.center_value
#print axioms ANNS.ChapterV.Affine.Gauge.graph
#print axioms ANNS.ChapterV.Affine.norm_support
#print axioms ANNS.ChapterV.Affine.norm_psh
#print axioms ANNS.ChapterV.Affine.Gauge.psh
#print axioms ANNS.ChapterV.Affine.Panels
#print axioms ANNS.ChapterV.Affine.Bundle.panels
#print axioms ANNS.ChapterV.Affine.Gauge.bounded
#print axioms ANNS.ChapterV.Affine.Gauge.chart_compact
#print axioms ANNS.ChapterV.Affine.Gauge.compact
#print axioms ANNS.ChapterV.Affine.Gauge.compact_level
#print axioms ANNS.ChapterV.Affine.Gauge.compact_band
#print axioms ANNS.ChapterV.Affine.Gauge.smooth
#print axioms ANNS.ChapterV.Affine.Gauge.distance
#print axioms ANNS.ChapterV.Affine.Gauge.scale
#print axioms ANNS.ChapterV.Affine.FirstOrder
#print axioms ANNS.ChapterV.Affine.Exhausts
#print axioms ANNS.ChapterV.Affine.Gauge.exhausts
#print axioms ANNS.ChapterV.Affine.theorem_4_10_i
#print axioms ANNS.ChapterV.Affine.Bundle.HasSection
#print axioms ANNS.ChapterV.Affine.Bundle.section_iff
#print axioms ANNS.ChapterV.Affine.Gauge.section_at
#print axioms ANNS.ChapterV.Affine.Gauge.continuous_center
#print axioms ANNS.ChapterV.Affine.Gauge.Patch
#print axioms ANNS.ChapterV.Affine.Gauge.patches
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.center_iff
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.propagate
#print axioms ANNS.ChapterV.Affine.Gauge.section_of_germ
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.active
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.liftGraph
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.hit
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.regular
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.formula
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.wave
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.wave_good
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.wave_zero
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.graphs
#print axioms ANNS.ChapterV.Affine.re_psh
#print axioms ANNS.ChapterV.Affine.re_max
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.wave_active
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.normalize
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.radial
#print axioms ANNS.ChapterV.Affine.tangent_estimate
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.exterior
#print axioms ANNS.ChapterV.Affine.Gauge.tilt
#print axioms ANNS.ChapterV.Affine.Gauge.upper
#print axioms ANNS.ChapterV.Affine.Gauge.radial_psh
#print axioms ANNS.ChapterV.Affine.Gauge.contact
#print axioms ANNS.ChapterV.Affine.Gauge.band
#print axioms ANNS.ChapterV.Affine.Sublinear
#print axioms ANNS.ChapterV.Affine.Gauge.boundary_bound
#print axioms ANNS.ChapterV.Affine.outside_connected
#print axioms ANNS.ChapterV.Affine.Bundle.open_projection
#print axioms ANNS.ChapterV.Affine.Gauge.exterior_fiber
#print axioms ANNS.ChapterV.Affine.Gauge.open_end
#print axioms ANNS.ChapterV.Affine.Gauge.into_interior
#print axioms ANNS.ChapterV.Affine.Gauge.rigidity
#print axioms ANNS.ChapterV.Affine.Gauge.infinity
#print axioms ANNS.ChapterV.Affine.BelowFirst
#print axioms ANNS.ChapterV.Affine.BelowFirst.sublinear
#print axioms ANNS.ChapterV.Affine.theorem_4_10_ii
#print axioms ANNS.ChapterV.Affine.single_bound
#print axioms ANNS.ChapterV.Affine.strict_fiber_bound
#print axioms ANNS.ChapterV.Affine.strict_bound
#print axioms ANNS.ChapterV.Affine.Gauge.Patch.slice
#print axioms ANNS.ChapterV.Affine.Gauge.max_dimension
#print axioms ANNS.ChapterV.Affine.Gauge.all_bottom
#print axioms ANNS.ChapterV.Affine.theorem_4_10_iii_high
#print axioms ANNS.ChapterV.Affine.Calculus.sq
#print axioms ANNS.ChapterV.Affine.Calculus.energy
#print axioms ANNS.ChapterV.Affine.Calculus.value
#print axioms ANNS.ChapterV.Affine.Calculus.formD
#print axioms ANNS.ChapterV.Affine.Calculus.sq_smooth
#print axioms ANNS.ChapterV.Affine.Calculus.rc_sq
#print axioms ANNS.ChapterV.Affine.Calculus.d_sq
#print axioms ANNS.ChapterV.Affine.Calculus.l_sq
#print axioms ANNS.ChapterV.Affine.Calculus.sq_value
#print axioms ANNS.ChapterV.Affine.Calculus.sq_pos
#print axioms ANNS.ChapterV.Affine.Calculus.energy_pos
#print axioms ANNS.ChapterV.Affine.Calculus.power
#print axioms ANNS.ChapterV.Affine.Calculus.power_smooth
#print axioms ANNS.ChapterV.Affine.Calculus.power_derivative
#print axioms ANNS.ChapterV.Affine.Calculus.power_value
#print axioms ANNS.ChapterV.Affine.Calculus.cross
#print axioms ANNS.ChapterV.Affine.Calculus.parallelogram
#print axioms ANNS.ChapterV.Affine.Calculus.root
#print axioms ANNS.ChapterV.Affine.Calculus.root_smooth
#print axioms ANNS.ChapterV.Affine.Calculus.root_value
#print axioms ANNS.ChapterV.Affine.Calculus.regularized
#print axioms ANNS.ChapterV.Affine.Calculus.formula_379
#print axioms ANNS.ChapterV.Affine.Calculus.formula_380
#print axioms ANNS.ChapterV.Affine.Calculus.weight
#print axioms ANNS.ChapterV.Affine.Calculus.weight_eq
#print axioms ANNS.ChapterV.Affine.Calculus.weight_pos
#print axioms ANNS.ChapterV.Affine.Calculus.weight_le
#print axioms ANNS.ChapterV.Affine.Calculus.lower
#print axioms ANNS.ChapterV.Affine.Calculus.weight_lower
#print axioms ANNS.ChapterV.Affine.Calculus.formD_size
#print axioms ANNS.ChapterV.Affine.Calculus.weight_size
#print axioms ANNS.ChapterV.Affine.Calculus.plus
#print axioms ANNS.ChapterV.Affine.Calculus.scaled
#print axioms ANNS.ChapterV.Affine.Calculus.formD_plus
#print axioms ANNS.ChapterV.Affine.Calculus.formD_scaled
#print axioms ANNS.ChapterV.Affine.Calculus.product_value
#print axioms ANNS.ChapterV.Affine.Calculus.cost
#print axioms ANNS.ChapterV.Affine.Calculus.step
#print axioms ANNS.ChapterV.Affine.Calculus.step_pos
#print axioms ANNS.ChapterV.Affine.Calculus.absorption
#print axioms ANNS.ChapterV.Affine.Calculus.Test
#print axioms ANNS.ChapterV.Affine.Calculus.weighted_value
#print axioms ANNS.ChapterV.Affine.Calculus.compensated
#print axioms ANNS.ChapterV.Affine.Calculus.base
#print axioms ANNS.ChapterV.Affine.Calculus.base_smooth
#print axioms ANNS.ChapterV.Affine.Calculus.d_anti
#print axioms ANNS.ChapterV.Affine.Calculus.modulus_value
#print axioms ANNS.ChapterV.Affine.Calculus.formD_bound
#print axioms ANNS.ChapterV.Affine.Calculus.co_d
#print axioms ANNS.ChapterV.Affine.Calculus.d_split
#print axioms ANNS.ChapterV.Affine.Calculus.base_test
#print axioms ANNS.ChapterV.Affine.Calculus.herm
#print axioms ANNS.ChapterV.Affine.Calculus.real_line
#print axioms ANNS.ChapterV.Affine.Calculus.nonnegative
#print axioms ANNS.ChapterV.Affine.Calculus.positive
#print axioms ANNS.ChapterV.Affine.Calculus.root_nonneg
#print axioms ANNS.ChapterV.Affine.Calculus.cut_slope
#print axioms ANNS.ChapterV.Affine.Calculus.cut_bound
#print axioms ANNS.ChapterV.Affine.Calculus.blend
#print axioms ANNS.ChapterV.Affine.Calculus.blend_smooth
#print axioms ANNS.ChapterV.Affine.Calculus.blend_sign
#print axioms ANNS.ChapterV.Affine.Calculus.gap
#print axioms ANNS.ChapterV.Affine.Calculus.localSum
#print axioms ANNS.ChapterV.Affine.Calculus.gap_pos
#print axioms ANNS.ChapterV.Affine.Calculus.gap_smooth
#print axioms ANNS.ChapterV.Affine.Calculus.local_smooth
#print axioms ANNS.ChapterV.Affine.Calculus.local_positive
#print axioms ANNS.ChapterV.Affine.pack
#print axioms ANNS.ChapterV.Affine.pack_good
#print axioms ANNS.ChapterV.Affine.projection_good
#print axioms ANNS.ChapterV.Affine.plainD
#print axioms ANNS.ChapterV.Affine.detect
#print axioms ANNS.ChapterV.Affine.Gauge.Frame
#print axioms ANNS.ChapterV.Affine.Gauge.frame
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.F
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.c
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.W
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.restore
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.here
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.good_F
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.good_c
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.good_W
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.split
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.packed
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.restore_good
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.coordinates
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.zero_F
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.isolated
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.window
#print axioms ANNS.ChapterV.Affine.read
#print axioms ANNS.ChapterV.Affine.Mild
#print axioms ANNS.ChapterV.Affine.read_congr
#print axioms ANNS.ChapterV.Affine.Mild.congr
#print axioms ANNS.ChapterV.Affine.Mild.c2
#print axioms ANNS.ChapterV.Affine.Mild.strict
#print axioms ANNS.ChapterV.Affine.Mild.read_add
#print axioms ANNS.ChapterV.Affine.Mild.add
#print axioms ANNS.ChapterV.Affine.Mild.zero
#print axioms ANNS.ChapterV.Affine.Mild.sum
#print axioms ANNS.ChapterV.Affine.strict_sum
#print axioms ANNS.ChapterV.Affine.Gauge.Φ
#print axioms ANNS.ChapterV.Affine.Gauge.lower
#print axioms ANNS.ChapterV.Affine.Gauge.upper_phi
#print axioms ANNS.ChapterV.Affine.Gauge.local_phi
#print axioms ANNS.ChapterV.Affine.Gauge.smooth_q
#print axioms ANNS.ChapterV.Affine.Gauge.mild
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.test
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.model
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.continuous_test
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.test_center
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.on_chart
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.piece
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.formula
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.flat
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.interior_eq
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.outside
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.mild
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.active
#print axioms ANNS.ChapterV.Affine.Gauge.Frame.Window.size
#print axioms ANNS.ChapterV.Affine.average
#print axioms ANNS.ChapterV.Affine.Gauge.bound_preserves
#print axioms ANNS.ChapterV.Affine.StrictExhaustion
#print axioms ANNS.ChapterV.Affine.Gauge.curve
#print axioms ANNS.ChapterV.Affine.Bundle.hausdorff
#print axioms ANNS.ChapterV.Affine.Bundle.countable
#print axioms ANNS.ChapterV.Affine.StrictExhaustion.stein
#print axioms ANNS.ChapterV.Affine.theorem_4_10_iii_curve
#print axioms ANNS.ChapterV.Affine.LinearPart.act
#print axioms ANNS.ChapterV.Affine.LinearPart.real_free
#print axioms ANNS.ChapterV.Affine.LinearPart.Torsion
#print axioms ANNS.ChapterV.Affine.LinearPart.Torsion.vanish
#print axioms ANNS.ChapterV.Affine.LinearPart.coeff
#print axioms ANNS.ChapterV.Affine.LinearPart.multiply
#print axioms ANNS.ChapterV.Affine.LinearPart.invert
#print axioms ANNS.ChapterV.Affine.LinearPart.frames
#print axioms ANNS.ChapterV.Affine.Presentation
#print axioms ANNS.ChapterV.Affine.Presentation.HasSection
#print axioms ANNS.ChapterV.Affine.Presentation.covers
#print axioms ANNS.ChapterV.Affine.Presentation.translation
#print axioms ANNS.ChapterV.Affine.Presentation.mixed
#print axioms ANNS.ChapterV.Affine.Presentation.radius
#print axioms ANNS.ChapterV.Affine.Presentation.forward
#print axioms ANNS.ChapterV.Affine.Presentation.inverse
#print axioms ANNS.ChapterV.Affine.Presentation.forward_good
#print axioms ANNS.ChapterV.Affine.Presentation.inverse_good
#print axioms ANNS.ChapterV.Affine.Presentation.chart
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction
#print axioms ANNS.ChapterV.Affine.Presentation.reduce
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.unit
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.section_iff
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.read
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.write
#print axioms ANNS.ChapterV.Affine.Presentation.BelowFirst
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.estimates
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.below
#print axioms ANNS.ChapterV.Affine.Presentation.PairBound
#print axioms ANNS.ChapterV.Affine.Presentation.PairBound.mono
#print axioms ANNS.ChapterV.Affine.Presentation.pair_of_shift
#print axioms ANNS.ChapterV.Affine.Presentation.PairBound.pole
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.near
#print axioms ANNS.ChapterV.Affine.Presentation.Panels
#print axioms ANNS.ChapterV.Affine.Presentation.FirstOrder
#print axioms ANNS.ChapterV.Affine.Presentation.panels
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.compact_bounds
#print axioms ANNS.ChapterV.Affine.Presentation.Reduction.first
#print axioms ANNS.ChapterV.Affine.Presentation.Exhaustion
#print axioms ANNS.ChapterV.Affine.Presentation.Rigidity
#print axioms ANNS.ChapterV.Affine.Presentation.Conclusion
#print axioms ANNS.ChapterV.Affine.Presentation.exhaustion
#print axioms ANNS.ChapterV.Affine.Presentation.rigidity
#print axioms ANNS.ChapterV.Affine.Presentation.curve
#print axioms ANNS.ChapterV.Affine.Presentation.high
#print axioms ANNS.ChapterV.Affine.theorem_4_10
