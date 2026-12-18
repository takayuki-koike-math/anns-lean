module

public import Oka.NormalizeLiftHol

/-! The holomorphic factorization and its uniqueness even among continuous lifts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
variable (d : Dense (normalPart A j)) (n : Normal B)

/-- The canonical lift of the map of topological spaces. -/
def factor : TopCat.of Y ⟶ TopCat.of (Branch A) :=
  TopCat.ofHom ⟨liftPoint a c u d n,liftPoint_cont a c u d n⟩

theorem factor_projection : factor a c u d n ≫ projection A = j := by
  ext y
  exact liftPoint_base a c u d n y

theorem factor_base (q : Y) : (factor a c u d n q).base = j q :=
  liftPoint_base a c u d n q

theorem factor_hol (h : Hol (functions A) (factor a c u d n q) b) :
    Hol B q (b ∘ factor a c u d n) := by
  obtain ⟨f,hf,e⟩ := hol_iff.mp h
  rw [factor_base] at hf
  exact (liftPoint_hol a c u d n hf).congr
    (((factor a c u d n).hom.continuous.tendsto q).eventually e.symm)

/-- The actual holomorphic morphism over the original map. -/
def factorMap : Grauert.Map B (functions A) (factor a c u d n) :=
  ofHol fun _ _ => factor_hol a c u d n

theorem factor_unique {k : TopCat.of Y ⟶ TopCat.of (Branch A)} (e : k ≫ projection A = j) :
    k = factor a c u d n := by
  have r (y : Y) : (k y).base = j y := congrArg (fun t => t y) e
  have va (y : Y) (h : y ∈ normalPart A j) : k y = factor a c u d n y := by
    have i : NormalAt A (k y).base := (r y).symm ▸ normalPart_iff.mp h
    exact i.unique ((r y).trans (factor_base a c u d n y).symm)
  ext y
  exact closure_minimal (fun z hz => va z hz)
    (isClosed_eq k.hom.continuous (factor a c u d n).hom.continuous) (d y)
end Oka.Grauert.Normalize
