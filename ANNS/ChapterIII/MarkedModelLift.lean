module

public import ANNS.ChapterIII.MarkedChartLift
public import ANNS.ChapterIII.MonomialPullFactors

/-! # ANNS III.2.71–72. Logarithmic lifts on analytic coordinate models -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}

theorem variable_free (p : Ω) (w : Fin m → LocalRing (model Ω) p) :
    ∃ g : FieldDer (constants (model Ω) p), ∀ i, g (variableGerm p i) = w i := by
  let g := combine (modelFrame p).dir w
  refine ⟨g,fun i => ?_⟩
  have hc := (modelFrame p).combine_coord w i
  have he : variableGerm p i = parameter p i + constants (model Ω) p (p.val i) :=
    (sub_add_cancel _ _).symm
  rw [he,g.add,g.constant,add_zero]
  exact hc

theorem variable_regular (p : Ω) (j : Fin m) :
    variableGerm p j ∈ nonZeroDivisors (LocalRing (model Ω) p) := by
  let _ := ((corollary_2_5 (example_2_3_domain Ω)).2 p).2.1
  apply mem_nonZeroDivisors_of_ne_zero
  obtain ⟨d,hd⟩ := variable_free p (fun _ => 1)
  intro e
  exact zero_ne_one (d.zero.symm.trans ((congrArg d e).symm.trans (hd j)))

theorem model_lift (f : model Ω ⟶ model Δ) (p : Ω)
    (v : Fin n → LocalRing (model Ω) p)
    (free : ∀ w : Fin n → LocalRing (model Ω) p,
      ∃ g : FieldDer (constants (model Ω) p), ∀ i, g (v i) = w i)
    (j : Fin n) (hs : v j ∈ nonZeroDivisors (LocalRing (model Ω) p))
    (pivot : Pullback.sharp f p (variableGerm (Ω := Δ) (f.val.base p) j) = v j)
    (forms : ∀ i, Pullback.sharp f p (variableGerm (Ω := Δ) (f.val.base p) i) = v i ∨
      Pullback.sharp f p (variableGerm (Ω := Δ) (f.val.base p) i) = v i * v j) :
    LogLift (constants (model Δ) (f.val.base p)) (constants (model Ω) p) (Pullback.sharp f p) (v j) := by
  let _ := ((corollary_2_5 (example_2_3_domain Ω)).2 p).1
  let z : Δ := f.val.base p
  refine coordinate_lift (u := variableGerm z) (c := z.val) (complex_residue _ _)
    (compatible f p) (parameter_span z) ?_ free j hs pivot forms
  intro i hu
  exact (modelFrame z).inside i (isUnit_of_map_unit (localMap f p) _ hu)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
