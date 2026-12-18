module

public import Oka.TraceIdealAction

/-! Only annihilation on stalks of the given fibre is needed. No finiteness or properness of its support is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily CompactTrace TraceScalar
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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}

theorem mem_pull (hu : p ∈ U) (a : Coeff S U) (ha : StalkRing.germ S hu a ∈ P p)
    (x : Fiber f p) :
    StalkRing.germ R (show x.val ∈ pre f U from contained p f hu x.property)
      (pull u.σ U a) ∈ IdealFamily.pulled u P x.val := by
  rcases x with ⟨x,rfl⟩
  rw [IdealFamily.pulled,← RegularSequence.pullAt_germ u x hu a]
  exact Ideal.mem_map_of_mem _ ha

def KillsOver (P : Ideals S) (v : M ⟶ N) : Prop :=
  ∀ x : Fiber f p, ∀ y ∈ part d (IdealFamily.pulled u P) M x.val, morph d x.val v y = 0

theorem of_kills (h : IdealFamily.Kills d (IdealFamily.pulled u P) v) :
    KillsOver u p d P v := fun x => h x.val

theorem scalar (h : KillsOver u p d P v) {z : StalkRing.stalk S p} (hz : z ∈ P p) :
    TraceGerm.scalar u.σ p M z ≫ traceMap f p v = 0 := by
  obtain ⟨U,_,hu,a,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens Y) from trivial)
  rw [TraceGerm.scalar_germ]
  apply kill d (contained p f hu) (pull u.σ U a) v
  intro x y
  let _ := StalkModule.structureAt d M x.val
  exact h x _ (Submodule.smul_mem_smul (mem_pull u p hu a hz x) Submodule.mem_top)
end Oka.Grauert.TraceIdeal
