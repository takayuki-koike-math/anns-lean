module

public import ANNS.ChapterIII.MarkedFullRealization

/-! # ANNS III.2.71–72. The full-centre construction commutes with open restriction and equivalent marked ideals -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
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
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
variable {K : Set R.space}
open OpenRestriction

theorem Route.FullCentres.congr (u : r.FullCentres A n D)
    (e : Equivalent A n B m) (f : r.Follow B m E) : r.FullCentres B m E := by
  induction r with
  | chart i => exact f
  | blow b => exact ⟨u.1.trans e.loci,f⟩
  | comp _ _ ih il =>
    obtain ⟨P,v,w⟩ := u
    obtain ⟨Q,v',w'⟩ := f
    exact (ih v e v').comp (il w (e.tail v.follow v') w')

theorem ClearsFull.congr (e : Equivalent A n B m) (a : ClearsFull A n K k) :
    ClearsFull B m K k := by
  obtain ⟨T,π,r,D,p,f,g⟩ := a
  obtain ⟨E,v,j,_⟩ := e.compare f.follow
  exact ⟨T,π,r,E,p,f.congr e v,by rwa [j]⟩

theorem Route.FullCentres.restrict (u : r.FullCentres A n D) (p : r.Unrestricted) :
    ∀ {S : LocRingSpC} (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
      ∃ (L : LocRingSpC) (q : L ⟶ S) (B : Square i q π) (s : Route q k),
        s.Unrestricted ∧ s.FullCentres (A.pull i) n (D.pull B.lift) := by
  induction r with
  | chart j =>
    intro S i hi
    obtain ⟨L,q,⟨B⟩⟩ := inverse_image i j
    have a := OpenRestriction.empty B p
    obtain ⟨e,he⟩ := iso_of_empty a
    let _ : LocallyRingedSpace.IsOpenImmersion q.val := he ▸ iso_open e
    refine ⟨L,q,B,.chart q,a,?_⟩
    change D.pull B.lift = (A.pull i).pull q
    rw [show D = A.pull j from u,← FiniteIdeal.pull_comp,B.comm,FiniteIdeal.pull_comp]
  | @blow _ _ π Z b =>
    intro S i hi
    obtain ⟨z,a,rfl⟩ := u
    subst Z
    obtain ⟨L,q,⟨B⟩⟩ := inverse_image i π
    obtain ⟨t,v,e⟩ := full_square B b a
    exact ⟨L,q,B,.blow t,True.intro,rfl,v,e.symm⟩
  | comp r s ih il =>
    intro S i hi
    obtain ⟨v,w⟩ := p
    obtain ⟨M,f,g⟩ := u
    obtain ⟨T,q,B,t,b,F⟩ := ih f v i
    obtain ⟨L,σ,P,l,d,G⟩ := il g w B.lift
    exact ⟨L,_,B.compose P,t.comp l,⟨b,d⟩,F.comp G⟩

theorem ClearsFull.on_open (g : IsComplexManifold R) (a : ClearsFull A n K k) :
    ∃ U : Opens R.space, K ⊆ U ∧ ClearsFull (A.pull (inclusion R U)) n univ k := by
  obtain ⟨T,π,r,D,p,f,v⟩ := a
  have h := analytic_closed (analytic_locus (r.manifold g) D.finite n)
  let U : Opens R.space := ⟨_,((Route.proper p).isClosedMap _ h).isOpen_compl⟩
  obtain ⟨L,q,B,s,u,w⟩ := f.restrict p (inclusion R U)
  refine ⟨U,fun _ hx y => v y hx,L,q,s,_,u,w,?_⟩
  rw [projected_pull]
  exact fun x hx => (x.property hx).elim

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
