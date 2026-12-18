module

public import Oka.TraceFrameBasis

/-! The actual traces of the chosen cohomology classes form a free basis over the base local ring. -/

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

abbrev columns : I → TraceTower.H u.σ p M q :=
  fun i => TraceRestriction.restrict f p M q (x i)

abbrev evaluate : (I → stalk S p) →ₗ[stalk S p] TraceTower.H u.σ p M q :=
  Fintype.linearCombination (stalk S p) (columns u q p x)

theorem linear (z : I → stalk S p) :
    TraceGerm.linear u.σ c p M hf q (FrameDomain.matrix u q c p x z) =
      evaluate u q p x z := by
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  let _ := TraceGerm.moduleAt u.σ p M q
  let e := TraceGerm.linear u.σ c p M hf q
  change e (Fintype.linearCombination _ (FibreFrame.atPoint u q c p x) z) =
    Fintype.linearCombination _ (columns u q p x) z
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (fun y : ↥(TraceTower.H u.σ p M q) => z i • y)
    (TraceRestriction.comparison u.σ c p M hf q (x i))

include c hf in
theorem bijective :
    Function.Bijective (evaluate u q p x) ↔ Function.Bijective (FrameDomain.matrix u q c p x) := by
  let e := TraceGerm.linear u.σ c p M hf q
  have eq : ⇑(evaluate u q p x) = ⇑e ∘ ⇑(FrameDomain.matrix u q c p x) :=
    funext fun z => (linear u q c p hf x z).symm
  rw [eq]
  refine ⟨fun t => ⟨fun _ _ r => t.1 (congrArg e r),fun y => ?_⟩,fun t => e.bijective.comp t⟩
  obtain ⟨z,hz⟩ := t.2 (e y)
  exact ⟨z,e.injective hz⟩

def basis : (I → stalk S p) ≃ₗ[stalk S p] TraceTower.H u.σ p M q :=
  LinearEquiv.ofBijective (evaluate u q p x) ((bijective u q c p hf x).mpr h)
end Oka.Grauert.TraceFrame
