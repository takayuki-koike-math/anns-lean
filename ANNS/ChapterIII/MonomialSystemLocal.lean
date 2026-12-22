module

public import ANNS.ChapterIII.MonomialSystemNear

/-! # ANNS III.2.71–72. Log resolution near a set from the monomial stalk test only on that set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2110000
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

theorem near_2_71 [Nonempty σ] {F : ι → Set L.space}
    (f : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion f.val] (h : Boundary F)
    (hi : LocallyFinitelyGenerated I.asModule)
    (he : ∀ x ∈ K, ∃ p, f.val.base p = x ∧
      Ideal.map (Pullback.sharp f p) (I.atPoint (f.val.base p)) = ⨆ t, term F p (w t)) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := by
  have ht (x) (hx : x ∈ K) : ∃ p, f.val.base p = x ∧
      Ideal.map (Pullback.sharp f p) (I.atPoint (f.val.base p)) = (ideal F w).atPoint p := by
    obtain ⟨p,hp,hq⟩ := he x hx
    exact ⟨p,hp,hq.trans (h.presentation w p).symm⟩
  obtain ⟨U,hu,g,hg,_,e⟩ := equal_restrictions f hi (h.ideal_coherent w).1 ht
  have ht' : Presented (Resolution.restrict I U) (inverse g F) w :=
    e.symm ▸ (h.presentation w).restrict g
  obtain ⟨T,π,a⟩ := ht'.resolution (h.restrict g)
  exact ⟨U,hu,T,π,a,a.formula_168⟩

theorem chart_2_71 [Nonempty σ] (f : model Ω ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion f.val] (hi : LocallyFinitelyGenerated I.asModule)
    (w : σ → Fin m → ℕ)
    (he : ∀ x ∈ K, ∃ p : Ω, f.val.base p = x ∧
      Ideal.map (Pullback.sharp f p) (I.atPoint (f.val.base p)) =
        Ideal.span (Set.range fun t => globalGerm (model Ω) p (function Ω (w t)))) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := by
  apply near_2_71 (w := w) f (coordinate_boundary Ω) hi
  intro x hx
  obtain ⟨p,hp,e⟩ := he x hx
  exact ⟨p,hp,e.trans ((coordinate_stalk p w).symm.trans ((coordinate_boundary Ω).presentation w p))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
