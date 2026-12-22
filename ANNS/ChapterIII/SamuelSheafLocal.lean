module

public import ANNS.ChapterIII.SamuelSheafModel

/-! # ANNS III.2.71–72. Local finite generation on arbitrary complex manifolds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

open Oka.AnalyticSheaf
open scoped HolStalk
variable {W : Opens Ω}
attribute [local instance] modelRing

theorem local_model {P₀ : System (model Ω)} (a : Local P₀) (k n d : ℕ) :
    Local (minorSystem (example_2_3_domain Ω) P₀ k n d) := by
  intro p
  obtain ⟨V,hv,t,z,hz⟩ := a p
  obtain ⟨W,hw,s,hs⟩ := spans_near (Ω := Ω) p k
  have l : V ⊓ W ≤ V := inf_le_left
  have r : V ⊓ W ≤ W := inf_le_right
  obtain ⟨v,e⟩ := model_description (hz.cut l) (hs.cut r) n d
  exact e.finite (x := p) ⟨hv,hw⟩

theorem minorSystem_pull (h : IsComplexManifold R) (P₀ : System R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold T) (k n d : ℕ) :
    minorSystem g (System.pull i P₀) k n d = System.pull i (minorSystem h P₀ k n d) := by
  funext y
  let _ := ((corollary_2_5 h).2 (i.val.base y)).1
  let _ := ((corollary_2_5 g).2 y).1
  obtain ⟨l,⟨w⟩⟩ := maximal_frame g y
  let W : Axes (constants T y) (Fin l) := ⟨w,complex_residue _ _⟩
  exact (minorIdeal_map (e := openStalk i y) W (compatible i y) (P₀ (i.val.base y)) k n d).symm

theorem minorSystem_local (h : IsComplexManifold R) {P₀ : System R}
    (a : Local P₀) (k n d : ℕ) : Local (minorSystem h P₀ k n d) := by
  intro x
  let t := h.chart.patches x
  have e := local_model (a.pull t.i) k n d
  rw [minorSystem_pull h] at e
  rw [← t.atCenter]
  exact e.image t.i t.center

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
