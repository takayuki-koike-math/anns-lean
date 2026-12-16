module

public import Oka.AtlasCoherence
public import Oka.CechDirectImage
public import Oka.GrauertVanishing

/-! Reduction of the proper direct image theorem to local analytic estimates
on the concrete restriction of ordered Čech cochains. All geometric and
cohomological comparisons in this reduction are proved here. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}


/-- A trivial presentation suffices where the cohomology vanishes. -/
def emptyWindow (h : ZeroOn M U) : Window M U where
  I := Empty
  J := Empty
  L := Empty
  fI := inferInstance
  fJ := inferInstance
  fL := inferInstance
  out := Empty.elim
  prev := Empty.elim
  repr _ _ _ := 0
  onto i s p hp := ⟨_,le_rfl,hp,0,mix_zero _ _,by rw [rst_id,h i s]⟩
  cut_repr _ _ _ _ := ⟨funext fun x => x.elim,(rst_zero _ _).symm⟩
  linear _ _ _ _ _ := ⟨funext fun x => x.elim,by simp⟩
  exact _ _ _ := iff_of_true rfl (fun _ hp => ⟨_,le_rfl,hp,0,funext fun x => x.elim⟩)

end

open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable {M : SheafOfModules.{0} A.R}


def Atlas.tests (a : Atlas B) (U : Opens Y) : Tests U where
  good := SteinOpen B
  small _ p hp := a p _ hp

namespace PairCover
variable (C : PairCover A f p) (g : Map A B f)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y] in
theorem le : C.small ≤ C.large := fun i _ h => C.inside i (subset_closure h)

abbrev reduction (M : SheafOfModules.{0} A.R) :=
  Cech.shrinkCover g.ringMap C.le M C.s.toList

/-- One can take a smaller basis than all Stein opens. -/
def AnalyticEstimates (M : SheafOfModules.{0} A.R) : Prop :=
  ∃ basis : Tests C.base,
    (∀ V, basis.good V → SteinOpen B V) ∧ Estimates (C.reduction g M) basis p C.s.card

variable (hM : Coherent A.R M) {basis : Tests C.base}
    (hb : ∀ V, basis.good V → SteinOpen B V)

include g hM hb in
theorem leray {V : Opens Y} (h : basis.good V) :
    Cech.Leray M C.large (pre f V) C.s.toList ∧ Cech.Leray M C.small (pre f V) C.s.toList := by
  obtain ⟨h₁,h₂⟩ := C.acyclic g hM (hb V h)
  exact ⟨Cech.Leray.of_intersections (by simpa using h₁),
    Cech.Leray.of_intersections (by simpa using h₂)⟩

include hM hb in
theorem compare : Comparison (C.reduction g M) basis :=
  Cech.comparison _ _ _ (by simpa using C.covers) fun _ h => C.leray g hM hb h

include hM hb in
def model (J : InjectiveResolution M) (q : ℕ) :
    Model ((Cech.tower g.ringMap M C.large C.s.toList).d q)
      ((Cech.tower g.ringMap M C.large C.s.toList).d (q+1))
      (Cech.H g.ringMap J q) C.base :=
  Cech.model _ J q basis (by simpa using C.large_covers) fun _ h => (C.leray g hM hb h).1

include hM in
theorem presentation (b : Atlas B) (q : ℕ) (h : C.AnalyticEstimates g M) :
    ∃ U : Opens Y, p ∈ U ∧
      Nonempty (Window (Cech.H g.ringMap (injectiveResolution M) q) U) := by
  obtain ⟨basis,hb,h⟩ := h
  by_cases he : q+1 ≤ C.s.card
  · exact window h (C.compare g hM hb) C.mem he (C.model g hM hb _ q)
  · by_cases hq : 0 < q
    · have hz : ZeroOn (((direct g.ringMap).rightDerived q).obj M) C.base := C.zeroOn g b hM hq (by omega)
      exact ⟨C.base,C.mem,⟨emptyWindow (ZeroOn.iso
        (Cech.iso g.ringMap (injectiveResolution M) q).symm hz)⟩⟩
    · have e : C.s = ∅ := Finset.card_eq_zero.mp (by omega)
      have empty : pre f C.base ≤ (⊥ : Opens X) := by simpa [e] using C.covers
      have hz : ZeroOn (Cech.H g.ringMap (injectiveResolution M) q) C.base := by
        apply (classModel (derivedComplex g.ringMap M) q C.base).zero
        intro V i x _ y hy
        exact ⟨V,le_rfl,hy,0,empty_eq (Resolution.term (injectiveResolution M) q)
          (D := pre f V) (fun _ h => empty (pre_le f i h)) _ _⟩
      exact ⟨C.base,C.mem,⟨emptyWindow hz⟩⟩
end PairCover

variable [LocallyCompactSpace Y] [SecondCountableTopology Y]

/-- The analytic input is on pairs of relatively compact Stein covers,
not on the derived functor or its cohomology sheaves. -/
theorem of_estimates (g : Map A B f) (b : Atlas B) (hM : Coherent A.R M)
    (h : ∀ y : Y, ∃ C : PairCover A f y, C.AnalyticEstimates g M) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply Transfer.coherent_via_iso (Cech.iso g.ringMap (injectiveResolution M) q)
  apply coherent_of_windows b.coherent
  intro p
  obtain ⟨C,hC⟩ := h p
  exact C.presentation g hM b q hC

theorem proper_of_estimates (g : Map A B f) (a : Atlas A) (b : Atlas B)
    (hf : IsProperMap f) (hM : Coherent A.R M)
    (h : ∀ (y : Y) (C : PairCover A f y), C.AnalyticEstimates g M) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply of_estimates g b hM _ q
  intro y
  obtain ⟨C⟩ := pairCover a hf y
  exact ⟨C,h y C⟩

end Oka.Grauert
