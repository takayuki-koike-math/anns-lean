module

public import ANNS.ChapterIII.MarkedModelLift

/-! # ANNS III.2.71–72. Vector fields in the analytic blowup panels -/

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
variable (c : Panel π y a)

theorem panel_lift (q : c.dom) :
    LogLift (constants (model a.domain) (c.down.val.base q)) (constants (model c.dom) q)
      (Pullback.sharp c.down q) (variableGerm q c.key) := by
  have h (i : Fin (m+(n+1))) :
      Pullback.sharp c.down q (variableGerm (Ω := a.domain) (c.down.val.base q) i) =
        globalGerm (model c.dom) q (pull c.down (coord a.domain i)) :=
    local_global c.down q _
  have e : Pullback.sharp c.down q (variableGerm (Ω := a.domain) (c.down.val.base q) c.key) =
      variableGerm q c.key := by rw [h,c.pull_lead]
  apply model_lift c.down q (variableGerm q) (variable_free q) c.key
    (variable_regular q c.key) e
  intro i
  refine Fin.addCases (m := m) (n := n+1) ?_ ?_ i
  · intro j
    left
    rw [h,c.pull_fixed]
  intro j
  by_cases he : j = c.pivot
  · subst j
    exact Or.inl e
  right
  rw [h,c.pull_ratio j he,map_mul]

theorem panel_compare (h : IsComplexManifold R) (b : Stage π Z) (q : c.dom)
    {D : Ideal (LocalRing (model a.domain) (c.down.val.base q))}
    {P : Ideal (LocalRing (model c.dom) q)}
    (e : Ideal.map (Pullback.sharp c.down q) D ≤
      (extendIdeal c.map (exceptional π Z)).atPoint q ^ (k+d) * P) :
    Ideal.map (Pullback.sharp c.down q) (jet (constants (model a.domain) (c.down.val.base q)) D d)
      ≤ (extendIdeal c.map (exceptional π Z)).atPoint q ^ k *
        jet (constants (model c.dom) q) P d := by
  apply (panel_lift c q).compare _ e
  rw [exceptional_reduced b h]
  exact c.factor_exceptional q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
