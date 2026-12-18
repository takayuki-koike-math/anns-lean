module

public import Oka.FiniteCoverPrincipal
public import Oka.FlatnessCancellation
public import Oka.RegularSystem

/-! Iterate termwise reduction over a regular sequence, requiring source regularity only along the given fibre. -/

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

theorem cancel_prefix {F : Type} [CommRing F] (m : List F) (z : F) (t : List F)
    (h : IsWeaklyRegular F (m ++ z :: t)) :
    ∀ v, z * v ∈ Ideal.ofList m → v ∈ Ideal.ofList m := by
  have e := (Flatness.cancels_iff F _).mpr h
    ⟨m.length,by simp⟩
  simp only [List.take_left,Ideal.mul_top,smul_eq_mul] at e
  change ∀ v, ((m ++ z :: t)[m.length]'(by simp)) * v ∈ Ideal.ofList m → v ∈ Ideal.ofList m at e
  rw [List.getElem_append_right le_rfl] at e
  simp only [Nat.sub_self,List.getElem_cons_zero] at e
  exact e

theorem GoodCover.cuts (r : GoodCover R B f Ω l) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent R M) (h : Along u M p d s)
    (m : List (stalk S p)) :
    let _ := StalkRing.ring D p
    IsWeaklyRegular (stalk S p) (m ++ s.map (StalkRing.global S p)) →
      Reduces (terms u c Ω l p M) (Ideal.ofList m)
        (terms u c Ω l p (Adic.Q u M s)) (Ideal.ofList (m ++ s.map (StalkRing.global S p))) := by
  let _ := StalkRing.ring D p
  dsimp only
  induction s generalizing m M with
  | nil =>
    intro _
    simp only [List.map_nil,List.append_nil]
    exact .refl
  | cons z s ih =>
    intro hs
    obtain ⟨a,e⟩ := (along_cons u M p d).mp h
    let t := StalkRing.global S p z
    have h' : IsWeaklyRegular (stalk S p) (m ++ [t] ++ s.map (StalkRing.global S p)) := by
      rw [List.append_assoc]
      exact hs
    have k := ih (M := fibre u M z) (hf.mono (fibre_support u M z))
      (fibre_coherent u M z hM) e (m ++ [t]) h'
    rw [Ideal.ofList_append,Ideal.ofList_singleton,List.append_assoc] at k
    have g := r.reduction u c p d b hf hM a (Ideal.ofList m)
      (cancel_prefix m t (s.map (StalkRing.global S p)) hs)
    exact Reduces.append (Reduces.snoc .refl g) k

theorem GoodCover.residue (r : GoodCover R B f Ω l) (b : Atlas B)
    (hf : ProperSupport f M) (hM : Coherent R M) (h : Along u M p d s)
    (hs : BaseRegular D p s) (e : Spans D p s) :
    let _ := StalkRing.ring D p
    Reduces (terms u c Ω l p M) ⊥ (terms u c Ω l p (Adic.Q u M s)) (maximal D p) := by
  let _ := StalkRing.ring D p
  have t := r.cuts u c p d b hf hM h [] hs
  rw [Ideal.ofList_nil,List.nil_append,show Ideal.ofList _ = maximal D p from e] at t
  exact t
end Oka.Grauert.Perfect
