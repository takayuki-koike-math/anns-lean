module

public import Oka.JointNonfreeLocus

/-! Simultaneous trivializations on a single neighbourhood, expressed in the category of modules over the slice. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ImageRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
open CohomologicalDimension LocalRank
variable (hc : (D.map ⊤).comp c = b.scalars)


def TrivialOn (N : SheafOfModules.{0} S) (U : Opens Y) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I = r ∧
    Nonempty (N.over U ≅ SheafOfModules.free (R := S.over U) I)

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem TrivialOn.cut (L : SheafOfModules.{0} S) {r : ℕ} (h : TrivialOn L V r) (i : W ≤ V) :
    TrivialOn L W r := by
  obtain ⟨I,fI,hr,⟨e⟩⟩ := h
  let s := cols L V e.inv
  have hs : Frame s := frame_of_iso e
  refine ⟨I,fI,hr,⟨trivialization (fun k => rst L i (s k)) ⟨Thickening.Generates.cut hs.1 i,?_⟩⟩⟩
  intro A j t ht
  exact hs.2 (j.trans i) t (by simpa only [Transfer.Equation,rst_rst] using ht)

include a b hf hM

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem trivialize (h : p ∉ singular u M) :
    ∃ (W : Opens Y) (_ : p ∈ W) (m : ℕ) (r : ℕ → ℕ),
      (∀ q ≥ m, r q = 0) ∧ ∀ q, TrivialOn (Parameter.image u M q) W (r q) := by
  obtain ⟨V,m,hp,e⟩ := grauert_support_vanishing u a b hf p
  have he (i : Fin m) : ∃ (r : ℕ) (U : Opens Y), p ∈ U ∧
      TrivialOn (Parameter.image u M i) U r := (outside u M p).mp h i
  choose r U hu ht using he
  obtain ⟨W,j,hw,l⟩ := Thickening.refine_all hp hu
  let d := fun q => if hq : q < m then r ⟨q,hq⟩ else 0
  refine ⟨W,hw,m,d,fun q hq => dite_eq_right (not_lt.mpr hq),?_⟩
  intro q
  unfold d
  split
  · next hq => exact TrivialOn.cut _ (ht ⟨q,hq⟩) (l _)
  · next hq =>
      have hz : ZeroOn (Parameter.image u M q) W :=
        ZeroOn.mono (e (L := M) subset_rfl hM q (le_of_not_gt hq)) j
      exact ⟨Empty,inferInstance,Fintype.card_empty,⟨trivialization _ (frame_empty _ hz)⟩⟩

end Oka.Grauert.ImageRank
