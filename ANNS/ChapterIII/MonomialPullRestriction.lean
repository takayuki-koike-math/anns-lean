module

public import ANNS.ChapterIII.MonomialPullExecute

/-! # ANNS III.2.71–72. Restriction of the labelled presentation and its schedule to open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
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
variable {W : Set R.space} (c : Panel π y a)

open Along
variable {i j : Fin m} {A B : Set R.space}

variable {i₀ : ι} {u : ι → ℕ} {w : σ → ι → ℕ}

variable [Fintype ι]

def inverse (f : T ⟶ R) (D : ι → Set R.space) : ι → Set T.space :=
  fun l => f.val.base ⁻¹' D l

omit [Fintype ι] in
theorem faces_inverse (f : T ⟶ R) (D : ι → Set R.space) : faces (inverse f D) ⊆ faces D := by
  rintro _ ⟨z,rfl⟩
  exact ⟨f.val.base z,rfl⟩

variable (f : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion f.val]

theorem Boundary.restrict (h : Boundary D) : Boundary (inverse f D) := by
  have ha (i : ι) : AnalyticSubset T (inverse f D i) := analytic_preimage (h.analytic i) f
  refine ⟨OpenRestriction.manifold f h.manifold,ha,fun z => ?_⟩
  obtain ⟨u⟩ := h.charts (f.val.base z)
  obtain ⟨B,g,k,q,hg,hq,hc,_,ht⟩ :=
    overlap_chart u.map f (p := u.p) (y := z) u.here (Equiv.refl _)
  apply axes_of_local (fun i => analytic_closed (ha i)) g q hq u.slot
  intro i
  apply Eventually.of_forall
  intro v
  have he : f.val.base (g.val.base v) = u.map.val.base (k.val.base v) := map_comp _ _ hc v
  change f.val.base (g.val.base v) ∈ D i.val ↔ v.val (u.slot i) = 0
  rw [he,u.on (i := i.val) i.property,ht]
  rfl

theorem term_inverse (p : T.space) (D : ι → Set R.space) (u : ι → ℕ) :
    Ideal.map (Pullback.sharp f p) (term D (f.val.base p) u) = term (inverse f D) p u := by
  change Ideal.mapHom (Pullback.sharp f p) (∏ i, branch D (f.val.base p) i ^ u i) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  exact congrArg (· ^ u i) (map_open f (D i) p)

theorem Presented.restrict (e : Presented I D w) : Presented (extendIdeal f I) (inverse f D) w := by
  intro p
  rw [extended_stalk,e,Ideal.map_iSup]
  exact iSup_congr fun t => term_inverse f p D (w t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
