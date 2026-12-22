module

public import ANNS.ChapterIII.MonomialExchangeCenter

/-! # ANNS III.2.71–72. Strict hypersurfaces remain transverse after an incident adapted center. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

open SurfaceDescent
variable {O O' : Type} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    {J : Ideal O} {V : Set M.ideal.object.space}


open Dimension Along
variable {α : Type} {z : O} {l : α ↪ Fin d} {s : Fin d → O}

theorem Boundary.incident_respects [Fintype ι] (b : Boundary (augmented W D))
    (hz : AnalyticSubset R Z) (hw : Z ⊆ W) (v : CompatibleCenter D Z) :
    Respects R (W ∪ selected D Finset.univ) Z := by
  rw [← selected_augmented]
  exact b.respects (b.add_hypersurface hz hw v)

theorem Boundary.incident_next [Finite ι] (b : Boundary (augmented W D))
    (d : Stage π Z) (hw : Z ⊆ W) (v : CompatibleCenter D Z) :
    Boundary (augmented (Modification.strict π Z W) (after π D Z)) :=
  b.augmented_next (b.add_hypersurface d.smooth.1 hw v) d

theorem Boundary.incident_up [Finite ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (d : Stage π Z) (a : AlongCenter M.ideal Z 1)
    (v : CompatibleCenter D Z) :
    Boundary (augmented (M.up d a).ideal.support (after π D Z)) := by
  rw [← strict_equation b.manifold d w a]
  apply b.incident_next d _ v
  rw [← locus_one]
  exact (centre_iff b.manifold M.finite d.smooth).mp a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
