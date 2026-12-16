import ANNS.ChapterII.PointFiberObstruction
import ANNS.ChapterII.PointFiberDimension
import ANNS.ChapterII.PointFiberFormula
import ANNS.ChapterII.PointFiberBundleMap

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Ringed Ringed.Modules Ringed.Descent Ringed.Descent.Frame
open Twist.LocalCoordinates Ringed.PointFiber
attribute [local instance] PointFiber.fiberModule

-- II.3.98 and II.3.110. First take the stalk, then reduce it modulo the maximal ideal.
example {S : LocRingSpC} (x : S.space) (M : Modules.Mod S.space.toRingedSpace) :
    (stalk M x ⧸ IsLocalRing.maximalIdeal (S.space.presheaf.stalk x) •
      (⊤ : Submodule (S.space.presheaf.stalk x) (stalk M x))) ≃+
      sec ((inverse (ofPoint x).val.toShHom).obj M) ⊤ :=
  fiberEquiv (ofPoint x) M

example {S : LocRingSpC} (x : S.space) :
    ExactFunctor (inverse (ofPoint x).val.toShHom) ↔ IsField (S.space.presheaf.stalk x) :=
  exact_iff_field (ofPoint x)

example {Ω : Opens ℂ} (x : Ω) : ¬ExactFunctor (inverse (Origin.ringMap x)) :=
  PointFiber.not_exact x

-- Base change of a fiber requires no finiteness assumption.
example {S T : LocRingSpC} (g : S ⟶ T) (x : S.space) (M : Modules.Mod T.space.toRingedSpace) :
    fiber T (g.val.base x) M ≃ₗ[ℂ] fiber S x ((inverse g.val.toShHom).obj M) :=
  pullbackLinear g x M

-- II.3.103. The following tests do not require globally constant rank.
example {S : LocRingSpC} (x : S.space) {M : Modules.Mod S.space.toRingedSpace}
    (hm : FiniteLocallyFree M) :
    Module.finrank ℂ (fiber S x M) = Twist.rank hm x :=
  dimension x hm

example {S : LocRingSpC} {M N : Modules.Mod S.space.toRingedSpace} (g : M ⟶ N)
    (hm : FiniteLocallyFree M) (hn : FiniteLocallyFree N) :
    IsIso g ↔ ∀ x : S.space, Function.Bijective (fiberMap x g) :=
  PointFiber.iso_iff g hm hn

-- II.3.108. The abstract identification with the bundle fiber evaluates actual sections.
open Ringed.BundleSections
example {T : TopCat.{0}} {B : Functions T} {V : T → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {P : Regular B V} (h : Framed P) {D : Opens T} (x : D) (s : sec P.sheaf D) :
    PointFiber.evaluation h x.val (sectionClass P x s) = P.ev s x :=
  evaluation_section h x s
