module

public import Oka.FormalFreeNeighbourhood

/-! Local freeness of given rank is equivalent to freeness over any proper adic completion. -/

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

variable (M) in
def Rank (r : ℕ) : Prop :=
  let _ := onThreads u q p d l M
  Nonempty (Module.Basis (Fin r) (baseRing D p P) ↥(threads u q p d M l))

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem is_basis :
    let _ := onThreads u q p d l M
    ∀ t : Module.Basis I (baseRing D p P) ↥(threads u q p d M l), Basis u q p d l (M := M) t := by
  let _ := onThreads u q p d l M
  dsimp only
  intro t
  have e : ⇑(Fintype.linearCombination (baseRing D p P) t) = ⇑t.equivFun.symm := by
    funext z
    rw [Fintype.linearCombination_apply,Module.Basis.equivFun_symm_apply]
  unfold Basis
  dsimp only
  rw [e]
  exact t.equivFun.symm.bijective

include c a b hf hM

theorem of_near {r : ℕ} (h : FreeNear (Parameter.image u M q) p r) :
    Rank u q p d l M r := by
  let _ := StalkRing.ring D p
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  let _ := onThreads u q p d l M
  obtain ⟨U,hp,I,fI,j,⟨t⟩⟩ := h
  let e := LinearEquiv.ofBijective _ (frame_basis c _ p (frame_of_iso t) hp)
  let w := (FormalFrame.vector (P p) e).trans (CompletedAction.stalkEquiv u q c p d l M a b hf hM)
  exact ⟨(Module.Basis.ofEquivFun w.symm).reindex (Fintype.equivFinOfCardEq j)⟩

include hj in
theorem rank_iff (r : ℕ) :
    Rank u q p d l M r ↔ FreeNear (Parameter.image u M q) p r := by
  let _ := onThreads u q p d l M
  refine ⟨fun ⟨t⟩ => ?_,of_near u q c p d l a b hf hM⟩
  have he := free_near u q c p d l a b hf hM hj t (is_basis u q p d l t)
  rwa [Fintype.card_fin] at he
end Oka.Grauert.FormalFree
