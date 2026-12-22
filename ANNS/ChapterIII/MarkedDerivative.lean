module

public import ANNS.ChapterIII.MarkedCentre
public import ANNS.ChapterIII.DomainFunctions

/-! # ANNS III.2.71–72. Holomorphic sections realizing each directional derivative on the whole open set -/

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

open Oka.AnalyticSheaf
open scoped HolStalk
variable {W : Opens Ω}

def slope (s : Sections (model Ω).space W) (v : H m) : H m → ℂ :=
  fun z => fderiv ℂ (Euclidean.extend W s) z v

theorem slope_analytic (s : Sections (model Ω).space W) (v : H m) :
    AnalyticOnNhd ℂ (slope s v) (ambientOpen Ω W) := by
  rintro _ ⟨p,hp,rfl⟩
  let ev : (H m →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v
  exact (ev.analyticAt _).comp (Euclidean.analytic hp s).fderiv

def differentiate (s : Sections (model Ω).space W) (v : H m) :
    Sections (model Ω).space W :=
  domainSections Ω W (sectionOfAnalytic Ω W _ (slope_analytic s v))

theorem slope_germ (s : Sections (model Ω).space W) (v : H m) (hp : p ∈ W) :
    center p (germAt (model Ω) hp (differentiate s v)) =
      Oka.germAt (slope s v) p.val (slope_analytic s v p.val ⟨p,hp,rfl⟩) := by
  change Holomorphic.stalkEquiv p ((domainStalk p).symm
    ((model Ω).space.presheaf.germ W p hp
      (domainSections Ω W (sectionOfAnalytic Ω W _ (slope_analytic s v))))) = _
  rw [← domainStalk_germ,RingEquiv.symm_apply_apply,Holomorphic.stalkEquiv_germ]
  exact Holomorphic.sectionAt_ofAnalytic _ _ _

theorem partial_germ (s : Sections (model Ω).space W) (i : Fin m) (hp : p ∈ W) :
    partialAt p i (germAt (model Ω) hp s) =
      germAt (model Ω) hp (differentiate s (Pi.single i 1)) := by
  apply (center p).injective
  rw [partialAt,FieldDer.pull_apply,Euclidean.atPoint,slope_germ]
  let v : H m := Pi.single i 1
  let f := Euclidean.extend W s
  apply Subtype.ext
  change (GermDer.dir v (Oka.germAt f p.val (Euclidean.analytic hp s))).val = _
  rw [GermDer.read v (f := fun z => f (z + p.val)) rfl]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z =>
    DFunLike.congr_fun (fderiv_comp_add_right (𝕜 := ℂ) (f := f) (x := z) p.val) v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
