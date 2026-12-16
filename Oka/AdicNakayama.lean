module

public import Oka.AdicCutStalk
public import Oka.AdicFibreSystem

/-! The finite stalk quotient detects support at a common zero, with nilpotents allowed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Parameter ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l m : List (Coeff S ⊤)}


theorem stalk_zero_iff (h : L.IsFiniteType) :
    Subsingleton (G c L p) ↔ p ∉ moduleSupport L := by
  refine ⟨fun e => Relative.off_of_germs h ?_,Principal.off_stalk c p⟩
  intro U hu s
  obtain ⟨W,hw,i,he⟩ := ComplexStalk.vanishes (show germ c L hu s = 0 from e.elim _ _)
  exact ⟨W,hw,i,he⟩

include c in
theorem cut_support (b : Atlas B) (h : Coherent S L) (hz : Vanishes D l p) :
    p ∉ moduleSupport (cut D L l) ↔ p ∉ moduleSupport L := by
  refine ⟨?_,fun e hs => e (support D L l hs)⟩
  induction l generalizing L with
  | nil => exact fun e => e
  | cons z l ih =>
    intro e
    have hc : Coherent S (modBy D L z) := cokernel_coherent _ h.1 h
    have hoff := ih hc (fun t ht => hz t (List.mem_cons_of_mem _ ht)) e
    apply (residue_zero_iff D c b h.1 (hz z List.mem_cons_self)).mp
    have hzero := Principal.off_stalk c p hoff
    exact ⟨fun x y => (quotientEquiv c p (times D L z)).injective (hzero.elim _ _)⟩

theorem residue_detects (b : Atlas B) (h : Coherent S L) (hz : Vanishes D l p) :
    Subsingleton (residue D c p L l) ↔ p ∉ moduleSupport L := by
  rw [← cut_support D c p b h hz,← stalk_zero_iff c p (coherent D L h l).1]
  let e := quotientStalk D c p L l
  exact ⟨fun h => ⟨fun _ _ => e.symm.injective (h.elim _ _)⟩,
    fun h => ⟨fun _ _ => e.injective (h.elim _ _)⟩⟩

theorem vanish_powers (hz : Vanishes D l p) (n : ℕ) : Vanishes D (mixed l (n+1)) p := by
  intro x hx
  obtain ⟨s,hs,t,_,rfl⟩ := mem_mixed.mp hx
  have e := hz s hs
  change B.ev ⟨p,trivial⟩ (D.map ⊤ s) = 0 at e
  change B.ev ⟨p,trivial⟩ (D.map ⊤ (s*t)) = 0
  rw [map_mul,map_mul,e,zero_mul]

end Oka.Grauert.Adic
