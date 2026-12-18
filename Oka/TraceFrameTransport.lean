module

public import Oka.TraceFrameColumns

/-! Compatibility with larger ideals, including changes of a quotient presentation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank RegularSequence Stein.Thickening TraceChange TraceTower StalkRing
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
variable {I : Type} [Fintype I] [T2Space X] (hf : ProperSupport f M)
variable (x : I → (under M).H q)
variable (h : Function.Bijective (FrameDomain.matrix u q c p x))
variable {J : Ideal (stalk S p)} {v : M ⟶ N}
variable (t : TraceChange.Reduces u.σ p q J v)

variable {K : Ideal (stalk S p)} {F : SheafOfModules.{0} R}
variable {w : M ⟶ F} (s : TraceChange.Reduces u.σ p q K w)

omit [Fintype I] [T2Space X] in
theorem factor_mod (e : J ≤ K) (z : I → stalk S p) :
    let _ := StalkRing.ring D p
    (fun i => Submodule.factor e (modIdeal J I z i)) = modIdeal K I z := by
  let _ := StalkRing.ring D p
  rfl

theorem transport (e : J ≤ K) (j : N ⟶ F) (a : v ≫ j = w) :
    let _ := StalkRing.ring D p
    ∀ z : I → stalk S p ⧸ J,
    induced u.σ p q j (quotient u q c p hf x h t z) =
      quotient u q c p hf x h s (fun i => Submodule.factor e (z i)) := by
  let _ := StalkRing.ring D p
  dsimp only
  intro z
  obtain ⟨y,rfl⟩ := onto J z
  rw [quotient_apply,← induced_comp,a,factor_mod,quotient_apply]

theorem coordinates (e : J ≤ K) (j : N ⟶ F) (a : v ≫ j = w)
    (z : TraceTower.H u.σ p N q) :
    let _ := StalkRing.ring D p
    (quotient u q c p hf x h s).symm (induced u.σ p q j z) =
      fun i => Submodule.factor e ((quotient u q c p hf x h t).symm z i) := by
  let _ := StalkRing.ring D p
  dsimp only
  apply (quotient u q c p hf x h s).injective
  rw [LinearEquiv.apply_symm_apply,← transport u q c p hf x h t s e j a,
    LinearEquiv.apply_symm_apply]
end Oka.Grauert.TraceFrame
