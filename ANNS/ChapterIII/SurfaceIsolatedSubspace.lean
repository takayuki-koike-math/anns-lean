module

public import ANNS.ChapterIII.SurfaceStrictAway
public import ANNS.ChapterIII.RegularSingularDrop
public import ANNS.ChapterIII.IsolatedDimension

/-! # ANNS III.2.71–72. Isolated points of the singular set on reduced complex curves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches
open Dimension Reduction
open ANNS.ChapterIII.RegularIntegration
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

theorem isolated_subspace {D : Set R.space} (h : IsComplexSpace R)
    (hd : AnalyticSubset R D) (hx : x ∈ D)
    (hz : ∀ p : (vanishing R D).base, p.val = x →
      localDim (vanishing R D).object p = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ D → y = x := by
  let p : (vanishing R D).base := ⟨x,(support_vanishing hd).ge hx⟩
  have ho := (zero_iff_isolated (canonical h hd).2.1 p).mp (hz p rfl)
  change IsOpen ({p} : Set (vanishing R D).base) at ho
  obtain ⟨V,hv,he⟩ := isOpen_induced_iff.mp ho
  have hxv : x ∈ V := (show p ∈ Subtype.val ⁻¹' V by rw [he]; exact mem_singleton p)
  filter_upwards [hv.eventually_mem hxv] with y hy hy'
  let q : (vanishing R D).base := ⟨y,(support_vanishing hd).ge hy'⟩
  have hq : q ∈ ({p} : Set (vanishing R D).base) := he ▸
    (show q ∈ Subtype.val ⁻¹' V from hy)
  exact congrArg Subtype.val (show q = p from hq)

theorem singular_isolated (h : IsComplexSpace R) (hr : Reduced R)
    (hx : x ∈ singular R) (hd : localDim R x ≤ 1) :
    ∀ᶠ y in 𝓝 x, y ∈ singular R → y = x := by
  apply isolated_subspace h (SingularLocus.analytic h) hx
  intro p he
  have hh := singular_drop h hr p
  rw [he] at hh
  have hp := (hh.trans hd)
  let S := (vanishing R (singular R)).object
  have hs := (canonical h (SingularLocus.analytic h)).2.1
  rw [← cast_ambient hs p] at hp ⊢
  change (↑(ambient S p) : WithBot ℕ∞) + 1 ≤ 1 at hp
  have hn : ambient S p + 1 ≤ 1 := by exact_mod_cast hp
  rw [show ambient S p = 0 by omega,Nat.cast_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
