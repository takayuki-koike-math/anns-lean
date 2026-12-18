module

public import Oka.FibreFrameGerms

/-! The chosen classes give a local frame of the direct image precisely when they span the closed fibre and the direct image is locally free of the right rank. -/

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

variable (x : I → (under M).H q)

include a b hf e hM hc

theorem frame_iff :
    (∃ U : Opens Y, p ∈ U ∧ Frame (onOpen u q x U)) ↔
      Spans u q c p d x ∧ FreeNear (Parameter.image u M q) p (Fintype.card I) := by
  constructor
  · rintro ⟨U,hp,t⟩
    exact ⟨(near_iff u q c p d a b hf e hM hc x).mpr ⟨U,hp,t.1⟩,
      near_of_basis c _ p _ (grauert_on_support u a b hf hM q) (frame_basis c _ p t hp)⟩
  exact fun ⟨s,r⟩ => near_frame u q c p d a b hf e hM x s r

theorem basis_of_frame {U : Opens Y} (hp : p ∈ U) (t : Frame (onOpen u q x U)) :
    IsBasis u q c p d x := by
  apply (basis_iff u q c p d x).mpr
  refine ⟨((frame_iff u q c p d a b hf e hM hc x).mp ⟨U,hp,t⟩).1,?_⟩
  rw [basis_dimension u q c p d a b hf e]
  exact basis_size D c _ p b hc _ (frame_basis c _ p t hp)

theorem basis_near (s : Spans u q c p d x)
    (r : FreeNear (Parameter.image u M q) p (Fintype.card I))
    (t : ∀ᶠ y in 𝓝 p, Function.Bijective (FlatFamily.beta u M c a b q y)) :
    ∀ᶠ y in 𝓝 p, IsBasis u q c y d x := by
  obtain ⟨U,hp,h⟩ := near_frame u q c p d a b hf e hM x s r
  filter_upwards [t,U.isOpen.mem_nhds hp] with y ty hy
  exact basis_of_frame u q c y d a b hf ty hM hc x hy h

theorem spans_near (s : Spans u q c p d x)
    (t : ∀ᶠ y in 𝓝 p, Function.Bijective (FlatFamily.beta u M c a b q y)) :
    ∀ᶠ y in 𝓝 p, Spans u q c y d x := by
  obtain ⟨U,hp,h⟩ := near u q c p d a b hf e hM x s
  filter_upwards [t,U.isOpen.mem_nhds hp] with y ty hy
  exact (near_iff u q c y d a b hf ty hM hc x).mpr ⟨U,hy,h⟩
end Oka.Grauert.FibreFrame
