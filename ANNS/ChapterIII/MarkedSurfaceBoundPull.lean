module

public import ANNS.ChapterIII.MarkedCleanCurve

/-! # ANNS III.2.71–72. Pulling a full-centre stopping bound along an open immersion when smooth stages persist -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

def FullRegular (A : FiniteIdeal R) (n : ℕ) : Prop :=
  ∀ {T : LocRingSpC} {π : T ⟶ R} {d : ℕ} (r : Route π d) {D : FiniteIdeal T},
    r.Unrestricted → r.FullCentres A n D → Smooth T (locus D.ideal n)

theorem FullRegular.tail (z : FullRegular A n)
    (b : Stage π (locus A.ideal n)) (a : AlongCenter A.ideal (locus A.ideal n) n) :
    FullRegular (A.up b a) n := by
  intro S ρ d s G u v
  exact z ((Route.blow b).comp s) ⟨True.intro,u⟩ ((Route.full_blow b a).comp v)

theorem FullRegular.surface (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 2)
    (hn : 0 < n) (a : MaximalOrder A.ideal n) : FullRegular A n := by
  obtain ⟨n,rfl⟩ : ∃ d, n=d+1 := ⟨n-1,by omega⟩
  intro T π d r D _ w
  apply (w.follow.maximum g a).surface_smooth (r.manifold g)
  intro y
  rw [r.localDim g y]
  exact hd _

theorem FullBound.pull (g : IsComplexManifold R) (hd : Dense A.ideal.supportᶜ)
    (hn : 0 < n) (z : FullRegular A n) (v : FullBound A n K k)
    (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    FullBound (A.pull i) n (i.val.base ⁻¹' K) k := by
  induction k generalizing R S with
  | zero =>
    rw [zero_iff,A.locus_pull,← preimage_compl]
    exact preimage_mono (zero_iff.mp v)
  | succ k ih =>
    obtain ⟨r,p,f⟩ := Route.full_id g
    have H := z r p (f A n)
    have e := hd.mono (compl_subset_compl.mpr
      ((locus_anti A.ideal hn).trans (locus_one _).le))
    obtain ⟨T,π,b,_⟩ := RegularCenter.step g H e
    have a := (centre_iff g A.finite H).mpr (Subset.refl _)
    rw [FullBound]
    intro L q t u
    have hq : BlowsUp (extendIdeal i (vanishing R (locus A.ideal n))) q := by
      rw [IdentityGluing.vanishing_pull,← A.locus_pull]
      exact RegularCenter.universal t
    obtain ⟨D⟩ := RegularCenter.comparison (RegularCenter.universal b) i hq
    rw [FiniteIdeal.up_square D b t rfl (A.locus_pull i n) a u]
    have v' := ih (A := A.up b a) (K := π.val.base ⁻¹' K) (RegularCenter.manifold g b)
      (a.dense A.finite b hd)
      (z.tail b a) (v.next b a) D.lift
    have he : q.val.base ⁻¹' (i.val.base ⁻¹' K) = D.lift.val.base ⁻¹' (π.val.base ⁻¹' K) := by
      ext y
      change i.val.base (q.val.base y) ∈ K ↔ π.val.base (D.lift.val.base y) ∈ K
      rw [D.point y]
    rwa [he]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
