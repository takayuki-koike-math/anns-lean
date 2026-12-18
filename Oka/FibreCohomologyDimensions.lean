module

public import Oka.FibreCohomologyPasting
public import Oka.FibreCohomologyMaps
public import Oka.ResidueRankSequences
public import Oka.GenericCohomologyBounds

/-! Kernel, image and cokernel dimensions of maps on fibre cohomology and generic computation by direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 126000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}

def cokernels (f : X ⟶ Y) (u : M ⟶ N) (y : Y) (q : ℕ) : ℕ :=
  after (pullback.fst f (pointIn y)) (pullback.snd f (pointIn y)) u q star

def images (f : X ⟶ Y) (u : M ⟶ N) (y : Y) (q : ℕ) :=
  Module.finrank ℂ (LinearMap.range (atFibre f u q y))

def nullities (f : X ⟶ Y) (u : M ⟶ N) (y : Y) (q : ℕ) :=
  Module.finrank ℂ (LinearMap.ker (atFibre f u q y))

theorem quotient (f : X ⟶ Y) (u : M ⟶ N) (y : Y) (q : ℕ) :
    Module.finrank ℂ (↥(group f N q y) ⧸ LinearMap.range (atFibre f u q y)) =
      cokernels f u y q := by
  rw [transport_eq]
  exact transport_corank star (toPoint f u q y) (toGerm f M q y) (toGerm f N q y).symm

theorem balance (u : M ⟶ N) (l : ProperSupport f.base N) (n : Coherent X.R N)
    (y : Y) (q : ℕ) :
    cokernels f u y q + images f u y q = dimension f N q y := by
  rw [← quotient]
  let _ := fibre_finite f N q y l n
  exact Submodule.finrank_quotient_add_finrank _

theorem nullity (u : M ⟶ N) (h : ProperSupport f.base M) (m : Coherent X.R M)
    (y : Y) (q : ℕ) :
    images f u y q + nullities f u y q = dimension f M q y := by
  let _ := fibre_finite f M q y h m
  exact LinearMap.finrank_range_add_finrank_ker _

theorem comparison (s : IsPullback j g f k) (u : M ⟶ N)
    (h : ProperSupport f.base M) (m : Coherent X.R M)
    (l : ProperSupport f.base N) (n : Coherent X.R N)
    (r : z ∉ Generic.exceptional g ((pull j).obj M))
    (t : z ∉ Generic.exceptional g ((pull j).obj N)) (q : ℕ) :
    cokernels f u (k.base z) q = after j g u q z := by
  let d := FibreProduct.canonical g (pointIn z)
  have := Generic.base_change (proper_module s h) (coherent_pull j m) d (fun _ => r) q
  have := Generic.base_change (proper_module s l) (coherent_pull j n) d (fun _ => t) q
  have e : pointIn z ≫ k = pointIn (X := Y) (k.base z) := point_unique _
  let a := pointIn z ≫ k
  calc
    _ = after (pullback.fst f a) (pullback.snd f a) u q star :=
      congrArg (fun i : pt ⟶ Y => after (pullback.fst f i) (pullback.snd f i) u q star) e.symm
    _ = _ := (unchanged (d.paste_horiz s) u h m l n (FibreProduct.canonical f a) q star).trans
      ((pasted _ _ _ _ _ _).trans (of_change d _ q star))
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
