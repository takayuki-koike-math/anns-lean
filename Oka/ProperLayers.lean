module

public import Oka.CechLayers
public import Oka.ThickRelations

/-! Coherence on thickenings follows from coherence on each reduced graded piece, by a finite descending induction on the same neighbourhood in all degrees. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Layers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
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
variable {p : Y} (C : PairCover A f p)
variable (u : Lift T D g)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (b : Atlas B) (hM : Coherent R M)


omit [T2Space Y] in
theorem zero_from {L F : SheafOfModules.{0} S} (h : Coherent S F) (e : IsZero L) :
    Coherent S L := by
  have h₁ : Epi (0 : F ⟶ L) := ⟨fun _ _ _ => e.eq_of_src _ _⟩
  have h₂ : Mono (0 : L ⟶ F) := ⟨fun _ _ _ => e.eq_of_tgt _ _⟩
  exact coherent_of_mono S (0 : L ⟶ F) (finite_epi _ h₁ h.1) h

open Stein.Open Locality
abbrev rel (q : ℕ) (M : SheafOfModules.{0} R) : SheafOfModules.{0} S :=
  ((direct u.σ).rightDerived q).obj M

include b hM in
theorem grade (i : P ≤ C.base) (q : ℕ) (h : Coherent B.R (imageModule g q (T.graded M))) :
    Coherent _ (restrict P (CoverComplex.H u.σ (T.quotient M) C.small C.s.toList q)) := by
  have hc : pre f P ≤ C.s.toList.toFinset.sup C.small :=
    (pre_le f i).trans (by simpa using C.covers)
  refine coherent_via_iso (onBase u M C.small C.s.toList q (Atlas.tests b P) hc ?_)
    (Open.coherent _ (restriction D h))
  intro W _ hw
  exact Cech.Leray.of_intersections (by
    simpa using (C.acyclic g (T.graded_coherent hM) hw).2)

include b hM in
theorem inductionOnCover (i : P ≤ C.base)
    (h : ∀ k q : ℕ, Coherent B.R (imageModule g q (T.graded (T.layer M k)))) :
    ∀ q : ℕ, Coherent _ (restrict P (CoverComplex.H u.σ M C.small C.s.toList q)) := by
  obtain ⟨n,hn⟩ := terminal (T := T) C u M
  have step (k : ℕ) (hk : k ≤ n) (q : ℕ) :
      Coherent _ (restrict P (CoverComplex.H u.σ (T.layer M k) C.small C.s.toList q)) := by
    induction hk using Nat.decreasingInduction generalizing q with
    | self =>
      exact zero_from (grade C u b (T.layer_coherent hM n) i q (h n q)) ((resF P S).map_isZero (hn q))
    | of_succ k _ ih =>
      have hl := T.layer_coherent hM k
      have gr := fun j => grade C u b hl i j (h k j)
      refine coherent_long (exactSeq C T u b hl) P q ?_ (ih q) (gr q) (ih (q+1))
      cases q with
      | zero =>
        exact (zero_from (gr 0)
          ((resF P S).map_isZero (CoverComplex.zeroH u.σ (T.quotient (T.layer M k))
            C.small C.s.toList))).1
      | succ q => exact (gr q).1
  exact step 0 (Nat.zero_le n)

include b hM in
theorem onCover (i : P ≤ C.base)
    (h : ∀ k q : ℕ, Coherent B.R (imageModule g q (T.graded (T.layer M k)))) (q : ℕ) :
    Coherent _ (restrict P (rel u q M)) := by
  have hc : pre f P ≤ C.s.toList.toFinset.sup C.small :=
    (pre_le f i).trans (by simpa using C.covers)
  exact coherent_via_iso (CoverComplex.compare u.σ M q (Atlas.tests b P) hc
    (fun _ hw => leray (T := T) C g hM hw)).symm (inductionOnCover C u b hM i h q)

include b hM in
theorem of_graded (a : Atlas A) (hf : IsProperMap f)
    (h : ∀ k q : ℕ, Coherent B.R (imageModule g q (T.graded (T.layer M k)))) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) := by
  apply coherent_of_basis
  intro y V hv
  obtain ⟨C⟩ := pairCover (f := f) a hf y
  exact ⟨C.base ⊓ V,inf_le_right,⟨C.mem,hv⟩,onCover C u b hM inf_le_left h q⟩

end Oka.Grauert.Layers
