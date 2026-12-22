module

public import ANNS.ChapterIII.MarkedContactInduced

/-! # ANNS III.2.71–72. Localizing full centers including open chart changes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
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

theorem open_square [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion π.val] (a : Square i q π) :
    LocallyRingedSpace.IsOpenImmersion q.val := by
  let _ : LocallyRingedSpace.IsOpenImmersion (q ≫ i).val := a.comm ▸ comp_open a.lift π
  obtain ⟨l,hl,e⟩ := sub_open (q ≫ i) i (by
    rintro _ ⟨x,rfl⟩
    exact ⟨q.val.base x,rfl⟩)
  have := OpenLift.mono i
  exact ((cancel_mono i).mp e : l = q) ▸ hl

theorem Route.FullCentres.localize (u : r.FullCentres A n D) :
    ∀ {S : LocRingSpC} (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
      ∃ (L : LocRingSpC) (q : L ⟶ S) (B : Square i q π) (s : Route q k),
        s.FullCentres (A.pull i) n (D.pull B.lift) := by
  induction r with
  | chart j =>
    intro S i hi
    obtain ⟨L,q,⟨B⟩⟩ := inverse_image i j
    let _ := open_square B
    refine ⟨L,q,B,.chart q,?_⟩
    change D.pull B.lift = (A.pull i).pull q
    rw [show D = A.pull j from u,← FiniteIdeal.pull_comp,B.comm,FiniteIdeal.pull_comp]
  | @blow _ _ π Z b =>
    intro S i hi
    obtain ⟨z,a,rfl⟩ := u
    subst Z
    obtain ⟨L,q,⟨B⟩⟩ := inverse_image i π
    obtain ⟨t,v,e⟩ := full_square B b a
    exact ⟨L,q,B,.blow t,rfl,v,e.symm⟩
  | comp r s ih il =>
    intro S i hi
    obtain ⟨M,f,g⟩ := u
    obtain ⟨T,q,B,t,F⟩ := ih f i
    obtain ⟨L,σ,P,l,G⟩ := il g B.lift
    exact ⟨L,_,B.compose P,t.comp l,F.comp G⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
