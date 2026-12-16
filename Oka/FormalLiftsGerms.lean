module

public import Oka.FormalLiftsKrull
public import Oka.GenerationObstruction

/-! Stalkwise lifting criteria for global sections of a coherent sheaf over a Stein space, and for epimorphisms on arbitrary ringed spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L K : SheafOfModules.{0} S}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) (p : Y) 
variable {U V : Opens Y} (e : K ⟶ L)

theorem vanishes (s : Sec L U)
    (h : ∀ (y : Y) (hy : y ∈ U), ComplexStalk.germ c L hy s = 0) : s = 0 := by
  choose V hv i hi using fun y : U => ComplexStalk.vanishes (h y.val y.property)
  apply local_eq L i (fun x hx => ⟨⟨x,hx⟩,hv _⟩)
  intro y
  rw [hi,rst_zero]

theorem germs (s : Sec L U) : lifts e s ↔
    ∀ (y : Y) (hy : y ∈ U), ∃ x : G c K y, morph c y e x = ComplexStalk.germ c L hy s := by
  rw [Generation.local_coker]
  constructor
  · intro h y hy
    apply (ComplexStalk.exact c y (ShortComplex.exact_cokernel e) _).mp
    change morph c y (cokernel.π e) (ComplexStalk.germ c L hy s) = 0
    rw [morph_germ,h,at_zero]
  · intro h
    apply vanishes c
    intro y hy
    obtain ⟨x,hx⟩ := h y hy
    rw [← morph_germ,← hx]
    exact zero_morph c (cokernel.condition e) x

include c in
theorem stalk_epi : Epi e ↔ ∀ y, Function.Surjective (morph c y e) := by
  refine ⟨fun h y => ComplexStalk.onto c y e,?_⟩
  intro h
  exact epi_of_lifts _ fun U s => (germs c e s).mpr fun y _ => h y _

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hK : Coherent S K) (hL : Coherent S L)
include D H hK hL c

theorem sections (s : Sec L ⊤) :
    (∃ t : Sec K ⊤, action e ⊤ t = s) ↔
      ∀ y, ∃ x : G c K y, morph c y e x = ComplexStalk.germ c L (p := y) trivial s := by
  rw [Generation.by_local e D H hK hL,germs c e]
  exact ⟨fun h y => h y trivial,fun h y _ => h y⟩
end Oka.Grauert.FormalLifts
