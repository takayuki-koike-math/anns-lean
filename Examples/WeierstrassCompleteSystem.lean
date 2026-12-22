import ANNS.ChapterIII.WeierstrassCompleteSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
open Filter Set ANNS.Projective ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.WeierstrassPlane ComplexGeometry.ProjectiveAtlas ComplexTangent
open scoped Topology PeriodPair LinearAlgebra.Projectivization
noncomputable section
open HolBundle KodairaEmbedding
open AnalyticGeometry AnalyticGeometry.CurveIndex
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] compactTorus connectedTorus hausdorffTorus
variable (L : PeriodPair)

example : Isomorphic (tripleLine L) (hyperplane L) := triple_iso L

example : Line.cl (hyperplane L) =
    lineOf (smooth L) ((3 : ℕ) • Principal.single (origin L)) := three_class L

example : Cartier.toWeil (smooth L) (divisorThree L) =
    (3 : ℕ) • Principal.single (origin L) := weil_three L

example : algebraicDegree (curvePure L) (Line.cl (hyperplane L)) = 3 :=
  degree_three L

example : algebraicDegree (curvePure L) (Line.cl (tripleLine L)) = 3 :=
  triple_degree L

example : Realizes (sections L) (parametrization L) := realizes L

example : Realizes (tripleSystem L) (parametrization L) := realizes_triple L

example (p : Torus L) : p ∈ patchAt L 0 ↔ p ≠ 0 := finite_patch L p

example (p : patchAt L 2) : entry L 2 0 p.val = 0 ↔ p.val = 0 :=
  entry_zero_iff L p

example : ∀ᶠ z in 𝓝 (0:ℂ), entry L 2 0 (project L z) * Y₀ L z = z ^ 3 :=
  entry_near_origin L

example :
    Associated (QuotientCoherence.germAt (surface L) (zero_patch L) (firstEntry L))
      (originEq L 0 ^ 3) := firstEntry_order L

example : Cartier.Defines (divisorThree L) (Fractions.liftUnit (entry_regular L)) :=
  defines_near L

example {z : ℂ} (h : z ∉ L.lattice) :
    ∃ a : Tautological.Fiber (parametrization L (project L z)),
      a.val = ![1,℘[L] z,℘'[L] z] ∧ values L (project L z) a = ![1,℘[L] z,℘'[L] z] :=
  values_finite L h

example :
    ∀ᶠ z in 𝓝 (0:ℂ), ∃ a : Tautological.Fiber (parametrization L (project L z)),
      a.val = liftAt L 0 z ∧ a.val ≠ 0 ∧
        values L (project L z) a = ![z ^ 3,z * X₀ L z,Y₀ L z] := values_zero L

example : Module.finrank ℂ (Global (tripleLine L)) = 3 := section_dimension L

example (s : Global (tripleLine L)) :
    ∃! v : H 3, tripleSystem L v = s := (section_bijective L).existsUnique s

example : Realizes (fullSystem L).toLinearMap (parametrization L) :=
  fullSystem_realizes L

example : (restrictedFS L).IsPositive := restrictedFS_positive L
example : (tripleFS L).IsPositive := tripleFS_positive L

example (i : Fin 3) (p : Torus L) (hp : p ∈ patchAt L i) :
    (restrictedFS L).weight (frameFS L i p) p =
      FubiniStudy.potential 1 (ratios (pivot (n:=2) i) (parametrization L p)) :=
  restrictedFS_weight L i hp

open HolBundle.Presentation HolBundle.Presentation.Hodge

example [MeasurableSpace (Torus L)] [BorelSpace (Torus L)]
    (G : Fundamental.Metric (curvePure L)) :
    Hodge.integral G (ChernProduct.curvature (restrictedFS L)) = (3 : ℂ) :=
  integral_restrictedFS L G

end

#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.compactTorus
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.connectedTorus
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.hausdorffTorus
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.curvePure
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.surface
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.hyperplane
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.patchAt
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.on_patch
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry_project
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry_good
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.evalLine
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.read_eval
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.read_basis
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.eval_good
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.sectionOf
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.ev_sectionOf
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.global_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.sections
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.ev_sections
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.section_system
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.realizes
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.side
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.patches
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.project_zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.finite_patch
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.zero_patch
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.two_patches
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry_zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.firstEntry
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry_unit
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry_near_origin
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry_parameter
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.curveDim
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.origin
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.originEq
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.maximal_eq_origin
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parameter_not_square
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.parameter_assoc
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.origin_unit
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.firstEntry_order
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.divisorOne
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.divisorThree
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.origin_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry_assoc
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.entry_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.divisorThree_value
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.defines_near
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.defines_away
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.write_coordinate
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.hyperplane_change
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.hyperplaneFrame
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.transition_value
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.transition_first
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.transition_equal
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.divisorSheaf_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.tripleLine
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.triple_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.weil_three
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.three_class
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.degree_three
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.triple_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.identify
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.translated
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.translated_good
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.onTriple
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.ev_onTriple
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.triple_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.tripleSystem
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.realizes_triple
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.identityLine
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.restrictedFS
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.restrictedFS_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.frameFS
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.restrictedFS_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.tripleFS
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.tripleFS_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.elliptic_case
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.functional
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.functional_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.values
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.values_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.values_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.values_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.section_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.section_dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.section_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.fullSystem
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.fullSystem_realizes
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.integral_hyperplane
#print axioms ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane.integral_restrictedFS
