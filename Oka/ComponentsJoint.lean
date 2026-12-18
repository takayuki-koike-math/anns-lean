module

public import Oka.ComponentsCommon

/-! Joint frames on the reduced layers of the analytic filtration, compatible with the incidence of all components of the support. The number of columns is prescribed by the actual stalk generator count. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Stein.Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (c : ℂ →+* Coeff S ⊤) {p : Y} {P E K : Set Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)

variable {n : ℕ} (hp : p ∈ stratum u M c n)
include a b hf hM hc hp

theorem joint :
    ∃ V : Opens Y, p ∈ V ∧ ∃ m : ℕ, (∀ q ≥ m, ZeroOn (Parameter.image u M q) V) ∧
      (∀ q, AlongFrame D c (stratum u M c n) (Parameter.image u M q) V (ranks u M c q p)) ∧
      ∀ y ∈ V, y ∈ stratum u M c n → ∀ Z : components A (moduleSupport M),
        (∃ x ∈ Z.val, f x = y) ↔ ∃ x ∈ Z.val, f x = p := by
  have k := simultaneous u M c a b hf hM hc hp
  obtain ⟨L,d,o,i⟩ := mem_nhds_iff.mp k
  obtain ⟨V,hv,m,t,e⟩ := Components.common u M c a b hf hM hc
    (E := stratum u M c n) (k.mono fun _ h hy => (h hy.1).2)
  let W := V ⊓ (⟨L,o⟩ : Opens Y)
  have j : W ≤ V := inf_le_left
  refine ⟨W,⟨hv,i⟩,m,fun q hq => ZeroOn.mono (t q hq) j,?_,
    fun y hy w => (d hy.2 w.1).1⟩
  intro q
  obtain ⟨I,fi,r,s,hs,_⟩ := e q
  exact along_frame D b c _ hc (Thickening.Generates.cut hs j) r (fun y hy w =>
    (d hy.2 w.1).2 q)

theorem free_stalk (q : ℕ) :
    let _ := StalkRing.ring D p
    let _ := structureAt c (Parameter.image u M q) p
    let J := along D (stratum u M c n) p
    Module.Free (stalk S p ⧸ J) (reducedVectors J (ComplexStalk.G c (Parameter.image u M q) p)) := by
  obtain ⟨V,hv,m,t,e,_⟩ := joint u M c a b hf hM hc hp
  exact free_along D c (e q) hv hp
end Oka.Grauert.Components
