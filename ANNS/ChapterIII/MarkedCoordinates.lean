module

public import ANNS.ChapterIII.MarkedSpan
public import ANNS.ChapterIII.SurfaceFrameStalk
public import ANNS.ChapterIII.ModelTaylor

/-! # ANNS III.2.71–72. Derivations on holomorphic germs in arbitrary dimension -/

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

theorem center_scalar (p : Ω) (z : ℂ) :
    center p (constants (model Ω) p z) = GermDer.scalar (H m) z := by
  exact center_ofFun p (fun _ => z) (fun _ => analyticAt_const)
    (show (domain Ω).Ring ⊤ from (model Ω).scalar z) (fun _ => rfl)

def partialAt (p : Ω) (i : Fin m) : FieldDer (constants (model Ω) p) :=
  (GermDer.direction (Pi.single i 1)).pull (center p) (center_scalar p)

theorem parameter_read (p : Ω) (j : Fin m) :
    (center p (parameter p j)).val =
      (↑(fun z : H m => z j) : Germ (𝓝 (0 : H m)) ℂ) := by
  rw [center_parameter]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun z => by
    change (z-0) j = z j
    rw [sub_zero])

theorem partial_parameter (p : Ω) (i j : Fin m) :
    partialAt p i (parameter p j) = if i = j then 1 else 0 := by
  apply (center p).injective
  rw [partialAt,FieldDer.pull_apply]
  let L : H m →L[ℂ] ℂ := ContinuousLinearMap.proj j
  rw [GermDer.linear (Pi.single i 1) L (parameter_read p j)]
  change GermDer.scalar (H m) ((Pi.single i (1 : ℂ) : H m) j) = _
  by_cases he : i = j
  · subst j
    rw [Pi.single_eq_same,ite_eq_left rfl,map_one,map_one]
  rw [Pi.single_eq_of_ne (Ne.symm he),ite_eq_right he,map_zero,map_zero]

def modelFrame (p : Ω) :
    Frame (constants (model Ω) p) (maximalIdeal (LocalRing (model Ω) p)) (Fin m) where
  coord := parameter p
  gen := parameter_span p
  dir := partialAt p
  delta := by
    intro i j
    by_cases h : i = j <;> simp [partial_parameter,h]

def Frame.pull {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {P : Ideal A} {Q : Ideal B} (w : Frame β Q ι) (e : A ≃+* B)
    (he : ∀ c, e (α c) = β c) (hp : Ideal.map e.toRingHom P = Q) :
    Frame α P ι where
  coord i := e.symm (w.coord i)
  gen := by
    rw [← P.comap_map_of_bijective e.toRingHom e.bijective,hp.trans w.gen]
    rw [show Ideal.comap e.toRingHom (Ideal.span (range w.coord)) =
        Ideal.map e.symm.toRingHom (Ideal.span (range w.coord)) by
          ext x
          rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
          exact ⟨fun h => ⟨_,h,e.symm_apply_apply _⟩,by
            rintro ⟨z,hz,h⟩
            exact (e.symm_apply_eq.mp h) ▸ hz⟩]
    rw [Ideal.map_span,← range_comp]
    rfl
  dir i := (w.dir i).pull e he
  delta i j := by
    apply e.injective
    rw [FieldDer.pull_apply,e.apply_symm_apply,w.delta]
    split <;> simp

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
