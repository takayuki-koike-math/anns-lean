module

public import ANNS.ChapterIII.MonomialSystemCoordinate

/-! # ANNS III.2.71–72. An equality of finitely generated stalks tested only over the requested set -/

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

variable {K : Set R.space}

theorem equal_open {J : DefiningIdeal R} (hi : LocallyFinitelyGenerated I.asModule)
    (hj : LocallyFinitelyGenerated J.asModule) :
    IsOpen {p : R.space | I.atPoint p = J.atPoint p} :=
  isOpen_iff_mem_nhds.mpr fun p hp =>
    StalkComparison.eq_near I J (I.finite_iff.mp hi p) (J.finite_iff.mp hj p) hp

theorem equal_restrictions (f : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion f.val]
    {J : DefiningIdeal L} (hi : LocallyFinitelyGenerated I.asModule)
    (hj : LocallyFinitelyGenerated J.asModule)
    (he : ∀ x ∈ K, ∃ p, f.val.base p = x ∧
      Ideal.map (Pullback.sharp f p) (I.atPoint (f.val.base p)) = J.atPoint p) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ g : R.restrict U ⟶ L,
      LocallyRingedSpace.IsOpenImmersion g.val ∧ g ≫ f = inclusion R U ∧
      Resolution.restrict I U = extendIdeal g J := by
  have h : K ⊆ f.val.base '' {p | (extendIdeal f I).atPoint p = J.atPoint p} := by
    intro x hx
    obtain ⟨p,hp,e⟩ := he x hx
    exact ⟨p,(extended_stalk f I p).trans e,hp⟩
  obtain ⟨U,hu,g,hg,hf,hs⟩ := RegularCenter.shrink f _ (equal_open (extend_finite f hi) hj) h
  refine ⟨U,hu,g,hg,hf,?_⟩
  unfold Resolution.restrict
  rw [← hf,extend_comp]
  apply DefiningIdeal.ext_stalk
  intro q
  have ht : (extendIdeal f I).atPoint (g.val.base q) = J.atPoint (g.val.base q) := hs ⟨q,rfl⟩
  rw [extended_stalk g,extended_stalk g,ht]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
