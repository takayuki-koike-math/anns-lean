module

public import Oka.FibreFrameColumns

/-! Nakayama criterion for global cohomology classes. On a closed fibre their span detects generation of the higher direct image at the base point. -/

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

def Spans : Prop := Function.Surjective (evaluate u q c p d x)
def IsBasis : Prop := Function.Bijective (evaluate u q c p d x)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem basis_iff :
    IsBasis u q c p d x ↔ Spans u q c p d x ∧ ClosedFibre.h u M c d q p = Fintype.card I := by
  constructor
  · intro t
    exact ⟨t.2,(LinearEquiv.ofBijective _ t).finrank_eq.symm.trans (Module.finrank_pi ℂ)⟩
  rintro ⟨t,j⟩
  have := Module.Finite.of_surjective (evaluate u q c p d x) t
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Module.finrank_pi ℂ).trans j.symm)).mpr t,t⟩

include a b hf e hM

theorem generates (t : Spans u q c p d x) :
    LocalRank.generates c (Parameter.image u M q) p (atPoint u q c p x) := by
  apply generate_of_columns D c _ p b _ (grauert_on_support u a b hf hM q).1
  intro y
  obtain ⟨z,hz⟩ := t (residue u q c p d a b hf e y)
  exact ⟨z,(residue u q c p d a b hf e).injective
    ((combination u q c p d a b hf e x z).trans hz)⟩

include hc in
theorem spans_iff :
    Spans u q c p d x ↔ LocalRank.generates c (Parameter.image u M q) p (atPoint u q c p x) := by
  refine ⟨generates u q c p d a b hf e hM x,fun t => ?_⟩
  unfold Spans
  rw [factor u q c p d a b hf e x]
  exact (residue u q c p d a b hf e).surjective.comp
    (columns_surjective D c _ p b hc _ t)

omit hM [LocallyCompactSpace X] [LocallyCompactSpace Y] [SecondCountableTopology X]
  [SecondCountableTopology Y] in
theorem basis_dimension :
    ClosedFibre.h u M c d q p = size D c (Parameter.image u M q) p :=
  (residue u q c p d a b hf e).finrank_eq.symm
end Oka.Grauert.FibreFrame
