module

public import Oka.MatrixCutStages
public import Oka.RegularCriterion

/-! Base change in one degree is equivalent to lifting the relations of the outgoing matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (p : Y) (d : ℂ →+* Coeff R ⊤) {s : List (Coeff S ⊤)}
variable [T2Space Y] [LocallyCompactSpace Y]
variable {J K L : Type}

theorem GoodCover.stagewise [Finite J] [Finite K]
    (r : GoodCover R B f Ω l) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
    (k : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O) (q : ℕ)
    (h : Along u M p d s) (hs : BaseRegular D p s) (e : Spans D p s) :
    let _ := StalkRing.ring D p
    ∀ {F : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p)}
      {G : (K → stalk S p) →ₗ[stalk S p] (L → stalk S p)},
    Presents (terms u c Ω l p M) q ⊥ F G →
      (Stagewise u M q c p s ↔ KernelLift (maximal D p) F) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  dsimp only
  intro F G v
  have t := r.stages u c p d b hf hM k hp q h [] hs (F := F) (G := G)
    (by rw [Ideal.ofList_nil]; exact v)
  rw [Ideal.ofList_nil] at t
  exact t.trans ((stages_iff (A := F) (l := s.map (StalkRing.global S p)) hs
    (Eq.trans e (maximal_eq D b p))).trans (by rw [maximal_eq D b p]))

theorem GoodCover.test [Finite J] [Finite K]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [SecondCountableTopology Y]
    (r : GoodCover R B f Ω l) (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M)
    (hM : Coherent R M) (k : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O)
    (q : ℕ) (h : Along u M p d s) (hs : BaseRegular D p s) (e : Spans D p s) :
    let _ := StalkRing.ring D p
    ∀ {F : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p)}
      {G : (K → stalk S p) →ₗ[stalk S p] (L → stalk S p)},
    Presents (terms u c Ω l p M) (q+1) ⊥ F G →
      (Function.Bijective (Adic.compare u M q c p s) ↔ KernelLift (maximal D p) F) := by
  let _ := StalkRing.ring D p
  dsimp only
  intro F G v
  exact (RegularSequence.criterion u M q c p a b hf hM
    (resolves_along u M c p d hf hM h) (RegularSequence.vanishes D p e)).trans
      (r.stagewise u c p d b hf hM k hp (q+1) h hs e v)
end Oka.Grauert.Perfect
