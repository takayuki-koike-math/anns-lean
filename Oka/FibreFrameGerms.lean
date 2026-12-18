module

public import Oka.FibreFrameSpanning

/-! The edge sections of specified global cohomology classes themselves generate locally as soon as their closed fibre values span. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable [T2Space X] [T2Space Y] (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M)
variable (e : Function.Bijective (FlatFamily.beta u M c a b q p))
variable {I : Type} [Fintype I]
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hM : Coherent R M) (hc : (D.map ⊤).comp c = b.scalars)

open Stein.Thickening

variable (x : I → (under M).H q)

abbrev onOpen (U : Opens Y) : I → Sec (Parameter.image u M q) U :=
  fun i => rst _ le_top (sections u q x i)

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] [Fintype I] in
theorem germs_of_open (hp : p ∈ V) :
    germs c (onOpen u q x V) hp = atPoint u q c p x :=
  funext fun i => at_res c le_top hp (sections u q x i)

include a b hf e hM

theorem near (t : Spans u q c p d x) :
    ∃ U : Opens Y, p ∈ U ∧ Generates (Parameter.image u M q) (onOpen u q x U) := by
  have g : LocalRank.generates c (Parameter.image u M q) p
      (germs c (sections u q x) (show p ∈ (⊤ : Opens Y) from trivial)) :=
    generates u q c p d a b hf e hM x t
  obtain ⟨U,i,hp,hg⟩ := near_generates c (grauert_on_support u a b hf hM q).1
    (show p ∈ (⊤ : Opens Y) from trivial) g
  exact ⟨U,hp,hg⟩

include hc in
theorem near_iff :
    Spans u q c p d x ↔
      ∃ U : Opens Y, p ∈ U ∧ Generates (Parameter.image u M q) (onOpen u q x U) := by
  refine ⟨near u q c p d a b hf e hM x,fun ⟨U,hp,hg⟩ => ?_⟩
  apply (spans_iff u q c p d a b hf e hM hc x).mpr
  rw [← germs_of_open u q c p x hp]
  exact germs_generate c hg hp

theorem near_frame (t : Spans u q c p d x)
    (r : FreeNear (Parameter.image u M q) p (Fintype.card I)) :
    ∃ U : Opens Y, p ∈ U ∧ Frame (onOpen u q x U) := by
  obtain ⟨V,hp,hg⟩ := near u q c p d a b hf e hM x t
  have g := basis_of_minimal D c _ p _ r (germs_generate c hg hp)
  obtain ⟨U,j,hu,hw⟩ := independent_near c (grauert_on_support u a b hf hM q) hg hp g.injective
  exact ⟨U,hu,by simpa only [onOpen,rst_rst] using hw⟩
end Oka.Grauert.FibreFrame
