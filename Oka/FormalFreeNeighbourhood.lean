module

public import Oka.FormalFreeComparison

/-! Approximation of any given formal basis by a frame on an actual neighbourhood, to any finite order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {M : SheafOfModules.{0} R} {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable {I : Type} [Fintype I] (hj : P p ≠ ⊤)
variable (w : I → threads u q p d M l)

include a b hM hj in
theorem neighbourhood (t : Basis u q p d l w) (n : ℕ) :
    ∃ (U : Opens Y) (hp : p ∈ U) (z : I → Sec (Parameter.image u M q) U),
      LocalRank.Frame z ∧ ∀ m ≤ n, ∀ i, send u q p d P M m
        (SupportTrace.equiv u.σ c p M hf q (germs c z hp i)) = ev u q p d M l m (w i) := by
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  obtain ⟨v,hv,g⟩ := representatives u q c p d l a b hf hM hj w t n
  have a' := (at_stalk u q c p hf v).mp hv
  obtain ⟨U,hp,z,hz,e⟩ := LocalRank.lift_basis c _ p _ (grauert_on_support u a b hf hM q) a'
  refine ⟨U,hp,z,hz,fun m le i => ?_⟩
  rw [e]
  change send u q p d P M m ((TraceFormal.linear u q c p hf)
    ((TraceFormal.linear u q c p hf).symm (v i))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact jet_eq u q c p d l a b hf hM w v m (down (P p) _ _ g le) i

include c a b hf hM hj in
theorem free_near (t : Basis u q p d l w) :
    FreeNear (Parameter.image u M q) p (Fintype.card I) := by
  obtain ⟨U,hp,z,hz,_⟩ := neighbourhood u q c p d l a b hf hM hj w t 1
  exact ⟨U,hp,I,inferInstance,rfl,⟨trivialization z hz⟩⟩
end Oka.Grauert.FormalFree
