module

public import Oka.SupportNilpotent
public import Oka.ThickGrauert

/-! Descending induction through the nilpotent filtration. At every step the same cover still carries the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Layers.Supported
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {P Q : Opens Y}
open Stein Stein.Thickening
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable {p : Y} (C : SteinPair A p)
variable (u : Lift T D g)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (b : Atlas B) (hM : Coherent R M)


open Stein.Open Locality

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y] in
theorem carries {P : Opens Y} (h : C.Covers f M) (i : P ≤ C.base) :
    Carries M (pre f P) (C.s.toList.toFinset.sup C.small) := by
  simpa using (Carries.mono h (pre_le f i) (le_refl _))

include b hM in
theorem grade (hc : C.Covers f M) (i : P ≤ C.base) (q : ℕ) (h : Coherent B.R (imageModule g q (T.graded M))) :
    Coherent _ (restrict P (CoverComplex.H u.σ (T.quotient M) C.small C.s.toList q)) := by
  have he := C.covers_of_le hc (support_le (ZeroOn.graded T (zero_off M)))
  refine coherent_via_iso (onSupport u M C.small C.s.toList q (Atlas.tests b P)
    (carries C he i) ?_)
    (Open.coherent _ (restriction D h))
  intro W _ hw
  exact Cech.Leray.of_intersections (by
    simpa using (C.acyclic g (T.graded_coherent hM) hw).2)

include b hM in
theorem inductionOnCover (hc : C.Covers f M) (i : P ≤ C.base)
    (h : ∀ k q : ℕ, Coherent B.R (imageModule g q (T.graded (T.layer M k)))) :
    ∀ q : ℕ, Coherent _ (restrict P (CoverComplex.H u.σ M C.small C.s.toList q)) := by
  have cover (k : ℕ) : C.Covers f (T.layer M k) :=
    C.covers_of_le hc (support_le (ZeroOn.layer T (zero_off M) k))
  obtain ⟨n,hn⟩ := terminal (T := T) C u M
  have step (k : ℕ) (hk : k ≤ n) (q : ℕ) :
      Coherent _ (restrict P (CoverComplex.H u.σ (T.layer M k) C.small C.s.toList q)) := by
    induction hk using Nat.decreasingInduction generalizing q with
    | self =>
      exact zero_from (grade C u b (T.layer_coherent hM n) (cover n) i q (h n q)) ((resF P S).map_isZero (hn q))
    | of_succ k _ ih =>
      have hl := T.layer_coherent hM k
      have gr := fun j => grade C u b hl (cover k) i j (h k j)
      refine coherent_long (exactSeq C T u b hl) P q ?_ (ih q) (gr q) (ih (q+1))
      cases q with
      | zero =>
        exact (zero_from (gr 0)
          ((resF P S).map_isZero (CoverComplex.zeroH u.σ (T.quotient (T.layer M k))
            C.small C.s.toList))).1
      | succ q => exact (gr q).1
  exact step 0 (Nat.zero_le n)

include b hM in
theorem onCover (hc : C.Covers f M) (i : P ≤ C.base)
    (h : ∀ k q : ℕ, Coherent B.R (imageModule g q (T.graded (T.layer M k)))) (q : ℕ) :
    Coherent _ (restrict P (rel u q M)) := by
  exact coherent_via_iso (CoverComplex.compareOnSupport u.σ M q (Atlas.tests b P) (carries C hc i)
    (fun _ hw => leray (T := T) C g hM hw)).symm (inductionOnCover C u b hM hc i h q)

end Oka.Grauert.Layers.Supported
