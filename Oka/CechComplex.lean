module

public import Oka.CechHomology
public import Oka.CoherentSequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Ordinary Čech cohomology in degree q as homology q+1. The term in degree zero is zero, so coefficient short exactness is needed only on nonempty intersections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CoverComplex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)


open Cech Locality Stein.Open ZeroObject

def item (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) :
    ℕ → SheafOfModules.{0} S
  | 0 => 0
  | n+1 => sheaf σ M Ω l (n+1)

def d (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) :
    ∀ n, item σ M Ω l n ⟶ item σ M Ω l (n+1)
  | 0 => 0
  | n+1 => differential σ M Ω l (n+1)

theorem sq (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) (n : ℕ) :
    d σ M Ω l n ≫ d σ M Ω l (n+1) = 0 := by
  cases n with
  | zero => exact zero_comp
  | succ n =>
    ext V x
    exact δδ (show Co M Ω (pre f V.unop) l (n+1) from x)

abbrev complex (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) :=
  CochainComplex.of (item σ M Ω l) (d σ M Ω l) (sq σ M Ω l)

abbrev H (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) (q : ℕ) :=
  (complex σ M Ω l).homology (q+1)

theorem zeroH (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) :
    IsZero ((complex σ M Ω l).homology 0) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  apply ShortComplex.exact_of_isZero_X₂
  exact isZero_zero (SheafOfModules.{0} S)

def rowIso (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) (q : ℕ) :
    H σ M Ω l q ≅ (ShortComplex.mk _ _ (sq σ M Ω l q)).homology := by
  refine (complex σ M Ω l).homologyIsoSc' q (q+1) (q+1+1) (by simp) (by simp) ≪≫
    eqToIso ?_
  simp only [HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',complex,CochainComplex.of,CochainComplex.of_d]

def changeZero {B L N M Z : SheafOfModules.{0} S} {v : B ⟶ L}
    (a : Model (0 : M ⟶ B) v N P) : Model (0 : Z ⟶ B) v N P where
  cl := a.cl
  onto := a.onto
  res := a.res
  sum := a.sum
  boundary := by
    rintro V i x y hx hy ⟨z,hz⟩
    exact a.boundary i x y hx hy ⟨0,hz⟩
  exact := by
    intro V i x hx
    rw [a.exact]
    constructor
    all_goals
      intro h p hp
      obtain ⟨W,j,hw,t,ht⟩ := h p hp
      exact ⟨W,j,hw,0,ht⟩

def model (M : SheafOfModules.{0} R) (q : ℕ) (basis : Tests P)
    (cover : pre f P ≤ l.toFinset.sup Ω)
    (ha : ∀ {D : Opens Y}, D ≤ P → basis.good D → Leray M Ω (pre f D) l) :
    Model (d σ M Ω l q) (d σ M Ω l (q+1))
      (Cech.H σ (injectiveResolution M) q) P := by
  have a := Cech.model σ (injectiveResolution M) q basis cover ha
  cases q with
  | zero => exact changeZero a
  | succ q => exact a

def compare (M : SheafOfModules.{0} R) (q : ℕ) (basis : Tests P)
    (cover : pre f P ≤ l.toFinset.sup Ω)
    (ha : ∀ {D : Opens Y}, D ≤ P → basis.good D → Leray M Ω (pre f D) l) :
    restrict P (H σ M Ω l q) ≅ restrict P (((direct σ).rightDerived q).obj M) :=
  (resF P S).mapIso (rowIso σ M Ω l q) ≪≫
    Actual.iso (C := ShortComplex.mk _ _ (sq σ M Ω l q)) (model σ M q basis cover ha) ≪≫
    (resF P S).mapIso (Cech.iso σ (injectiveResolution M) q).symm

end Oka.Grauert.CoverComplex
