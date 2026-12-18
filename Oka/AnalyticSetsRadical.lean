module

public import Oka.AnalyticSetsCorrespondence

/-! Extension of arbitrary ideals to analytic stalks commutes with radicals. The finitely many equations below are chosen separately at each point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}
variable (I J : Ideal (Coeff S ⊤)) (g : Coeff S ⊤)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hs : Coherent S (SheafOfModules.unit S))
variable (H : IsStein B)

include D b c hs

theorem germs (p : Y) :
    ∃ (F : Finset I) (V : Opens Y), p ∈ V ∧
      ∀ y ∈ V, ext I y = idealAt (fun j : F => family I j.val) y := by
  obtain ⟨F,V,_,hv,e⟩ := local_equations D b c (family I) hs
    (show p ∈ (⊤ : Opens Y) from trivial)
  exact ⟨F,V,hv,fun y hy => (ext_eq I y).trans (e y hy)⟩

include H

theorem ext_zeros (p : Y) :
    let _ := StalkRing.ring D p
    ext (zeroIdeal D (zeros D I)) p = (ext I p).radical := by
  let _ := StalkRing.ring D p
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr
    (fun g hg => germ_vanishes D b c I g hs hg p)) ?_
  obtain ⟨F,V,hv,e⟩ := germs D b c I hs p
  let f (j : F) := family I j.val
  rw [e p hv]
  exact (stalk_radical D b f H hs p).ge.trans
    (Ideal.map_mono (anti D (show zeros D I ⊆ zeroSet D f from fun _ h j => h j.val)))

theorem ext_radical (p : Y) :
    let _ := Adic.ring D
    let _ := StalkRing.ring D p
    ext I.radical p = (ext I p).radical := by
  let _ := Adic.ring D
  exact (ext_sat D b c I.radical hs p).symm.trans
    ((congrArg (fun J => ext J p) (nullstellensatz D b c I hs H)).trans
      (ext_zeros D b c I hs H p))

theorem sat_radical_sat :
    let _ := Adic.ring D
    sat (sat I).radical = sat I.radical := by
  let _ := Adic.ring D
  exact (nullstellensatz D b c (sat I) hs H).trans
    ((congrArg (zeroIdeal D) (zeros_sat D b c I hs)).trans
      (nullstellensatz D b c I hs H).symm)
end Oka.Grauert.AnalyticSets
