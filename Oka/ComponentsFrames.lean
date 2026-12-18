module

public import Oka.ComponentsBasis

/-! Frames along a reduced subset are honest section families, defined on an ambient neighbourhood. Their columns give bases over the quotient rings at every point of the subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}
variable {M : SheafOfModules.{0} S} {I : Type} [Fintype I] (s : I → Sec M U)
variable (hc : (D.map ⊤).comp c = b.scalars)

def AlongFrame (E : Set Y) (M : SheafOfModules.{0} S) (U : Opens Y) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I = r ∧
    ∃ s : I → Sec M U, Generates M s ∧ ∀ y (hy : y ∈ U), y ∈ E →
      let _ := StalkRing.ring D y
      let _ := structureAt c M y
      Function.Bijective (columns (along D E y) (germs c s hy))

include hc in
theorem along_frame (k : Generates M s) {r : ℕ} (i : Fintype.card I = r)
    (d : ∀ y ∈ U, y ∈ E → size D c M y = r) : AlongFrame D c E M U r :=
  ⟨I,inferInstance,i,s,k,fun _ hy _ => basis_at D b c s hc k
    (fun z hz h => (d z hz h).trans i.symm) hy⟩

theorem free_along {r : ℕ} (t : AlongFrame D c E M U r) (hp : p ∈ U) (k : p ∈ E) :
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    Module.Free (stalk S p ⧸ along D E p) (reducedVectors (along D E p) (ComplexStalk.G c M p)) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  obtain ⟨I,_,_,s,_,e⟩ := t
  exact Module.Free.of_equiv (LinearEquiv.ofBijective
    (columns (along D E p) (germs c s hp)) (e p hp k))
end Oka.Grauert.Components
