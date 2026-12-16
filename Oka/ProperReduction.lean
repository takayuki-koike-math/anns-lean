module

public import Oka.StalkObstructions
public import Oka.GrauertJets

/-! After taking the actual derived direct image, reduction by one function with finite zero set is coherent. No base change isomorphism is assumed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech SiteSections
variable {M N L : SheafOfModules.{0} A.R}
variable (g : Map A B f) (C : PairCover A f p) {n q : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
open Montel AtPoint
variable (sm : Smooth A) (a : Atlas A) (b : Atlas B) (bc : B.Calculus)
variable (hf : IsProperMap f) (hM : Coherent A.R M)
variable (s : B.Global) (hs : {y | B.val s y = 0}.Finite)


section
omit [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [T2Space Y]
variable {F : SheafOfModules.{0} B.R}

theorem Cuts.away (b : Atlas B) (s : B.Global) (h : ∀ x ∈ U, B.val s x ≠ 0) :
    ZeroOn (Cuts.quotient F s) U ∧ ZeroOn (Cuts.torsion F s) U := by
  have aux (D : SheafOfModules.{0} B.R)
      (hz : ∀ (V : Opens Y), (∃ d, d * ρ B.R (le_top (a := V)) s = 1) → ZeroOn D V) :
      ZeroOn D U := by
    intro W i t
    choose P hp d hd using fun x : W => b.inverse x s (h x (i x.property))
    apply local_eq _ (A := fun x => W ⊓ P x) (fun _ => inf_le_left)
      (fun x hx => ⟨⟨x,hx⟩,hx,hp ⟨x,hx⟩⟩)
    intro x
    rw [rst_zero]
    exact hz _ ⟨d x,hd x⟩ inf_le_right _
  exact ⟨aux _ (fun _ e => Cuts.quotient_off s (.inr e)),
    aux _ (fun _ e => Cuts.torsion_off s (.inr e))⟩
end

include sm a bc hf hM hs in
theorem small_cuts (q : ℕ) (p : Y) :
    Small (H g.ringMap (injectiveResolution (Cuts.quotient M (scalar g s))) q) p ∧
    Small (H g.ringMap (injectiveResolution (Cuts.torsion M (scalar g s))) q) p := by
  have ht := Cuts.away (F := M) a (scalar g s)
    (U := pre f ⟨{y | B.val s y = 0}ᶜ,hs.isClosed.isOpen_compl⟩)
    (fun _ hx e => hx ((g.ev s ⟨_,trivial⟩).symm.trans e))
  exact ⟨small_image g _ sm a bc hf (cokernel_coherent _ hM.1 hM) hs ht.1 q p,
    small_image g _ sm a bc hf (kernel_coherent _ hM hM) hs ht.2 q p⟩

include b in
def calculation (h : Coherent A.R M) (q : ℕ) :
    Calc g C M q (H g.ringMap (injectiveResolution M) q) :=
  C.model g h (basis := b.tests C.base) (fun _ h => h) _ q

abbrev imageModule (q : ℕ) (M : SheafOfModules.{0} A.R) :=
  ((direct g.ringMap).rightDerived q).obj M

include sm a b bc hf hM hs in
theorem proper_reduction_stalk (q : ℕ) (p : Y) :
    Small (Cuts.quotient (imageModule g q M) s) p := by
  obtain ⟨C⟩ := pairCover a hf p
  let _ : IsNoetherianRing (K B) := constants_noetherian bc (U := ⊤) ⟨p,trivial⟩
  let u := Cuts.multiply M (scalar g s)
  let e := Cech.iso g.ringMap (injectiveResolution M) q
  let t := Cuts.multiply (imageModule g q M) s
  let w := e.inv ≫ cokernel.π t
  exact reduce_finite g C b hM s (calculation g C b hM q)
    (calculation g C b (cokernel_coherent u hM.1 hM) q)
    (calculation g C b (kernel_coherent u hM hM) (q+1))
    (small_cuts g sm a bc hf hM s hs q p).1
    (small_cuts g sm a bc hf hM s hs (q+1) p).2 w
    (by unfold w; rw [← Category.assoc,Cuts.natural,Category.assoc,cokernel.condition,comp_zero])

theorem isolated_finite {F : SheafOfModules.{0} B.R} {D : Set Y} (hd : D.Finite)
    (h : ZeroOn F ⟨Dᶜ,hd.isClosed.isOpen_compl⟩) (p : Y) :
    ∃ U : Opens Y, p ∈ U ∧ isolated F p U := by
  refine ⟨⟨(D \ {p})ᶜ,hd.sdiff.isClosed.isOpen_compl⟩,fun e => e.2 rfl,?_⟩
  intro V i hn t
  apply h _ t
  intro x hx hD
  exact (i hx) ⟨hD,fun e => hn ((show x = p from e) ▸ hx)⟩

include sm a b bc hf hM hs in
theorem proper_reduction (q : ℕ) :
    Coherent B.R (Cuts.quotient (imageModule g q M) s) :=
  coherent_isolated b (proper_reduction_stalk g sm a b bc hf hM s hs q)
    (isolated_finite hs (Cuts.away b s (fun _ h => h)).1)

end Oka.Grauert
