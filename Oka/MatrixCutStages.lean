module

public import Oka.MatrixCutCohomology

/-! Test the whole sequence on the same finite matrix, also when the number of parameters is zero. -/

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

theorem GoodCover.stages (r : GoodCover R B f Ω l) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent R M)
    (k : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O) (q : ℕ)
    (h : Along u M p d s) (m : List (stalk S p)) :
    let _ := StalkRing.ring D p
    IsWeaklyRegular (stalk S p) (m ++ s.map (StalkRing.global S p)) →
    ∀ {F : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p)}
      {G : (K → stalk S p) →ₗ[stalk S p] (L → stalk S p)},
    Presents (terms u c Ω l p M) q (Ideal.ofList m) F G →
      (Stagewise u M q c p s ↔ Stages F (Ideal.ofList m) (s.map (StalkRing.global S p))) := by
  let _ := StalkRing.ring D p
  dsimp only
  induction s generalizing m M with
  | nil =>
    intro _ _ _ _
    exact Iff.rfl
  | cons z s ih =>
    intro hs F G v
    obtain ⟨a,e⟩ := (along_cons u M p d).mp h
    let t := StalkRing.global S p z
    have h' : IsWeaklyRegular (stalk S p) (m ++ [t] ++ s.map (StalkRing.global S p)) := by
      rw [List.append_assoc]
      exact hs
    have hz := cancel_prefix m t (s.map (StalkRing.global S p)) hs
    have cut := r.reduction u c p d b hf hM a (Ideal.ofList m) hz
    have v' : Presents (terms u c Ω l p (fibre u M z)) q (Ideal.ofList (m ++ [t])) F G := by
      rw [Ideal.ofList_append,Ideal.ofList_singleton]
      exact v.reduce cut
    have j := ih (M := fibre u M z) (hf.mono (fibre_support u M z))
      (fibre_coherent u M z hM) (GoodCover.carries k (fibre_support u M z))
      e (m ++ [t]) h' v'
    rw [Ideal.ofList_append,Ideal.ofList_singleton] at j
    rw [stagewise_cons,List.map_cons,Stages]
    exact and_congr ((r.cancels u c b hM k hp q z).symm.trans (v.cancels hz)) j
end Oka.Grauert.Perfect
