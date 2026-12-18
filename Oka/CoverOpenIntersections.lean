module

public import Oka.FiniteCoverCalculation
public import Oka.LocalBaseFamily

/-! Intersections in the restricted cover and their exact identification with ambient opens. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω : I → Opens X} {l : List I} {a : I} {n : ℕ}
variable {L H : Opens X} {V W : Opens L} {P Q : Opens X}

abbrev pieces (L : Opens X) (Ω : I → Opens X) (i : I) := down L (Ω i)

theorem piece_inf (L : Opens X) (V : Opens L) (P : Opens X) :
    Open.up L (V ⊓ down L P) = Open.up L V ⊓ P := by
  ext x
  by_cases h : x ∈ L
  · let y : L := ⟨x,h⟩
    exact (up_mem L y).trans (and_congr (up_mem L y).symm Iff.rfl)
  · exact iff_of_false (fun k => h (up_le _ k)) (fun k => h (up_le _ k.1))

theorem piece_area (Ω : I → Opens X) (V : Opens L) (t : Pick l n) :
    Open.up L (area (pieces L Ω) V t) = area Ω (Open.up L V) t := by
  induction t generalizing V with
  | nil => rfl
  | skip _ ih => exact ih V
  | @take _ a _ t ih =>
    change Open.up L (area (pieces L Ω) (V ⊓ down L (Ω a)) t) =
      area Ω (Open.up L V ⊓ Ω a) t
    rw [ih,piece_inf]

theorem piece_le (i : Open.up L V ≤ P) (Ω : I → Opens X) (t : Pick l n) :
    Open.up L (area (pieces L Ω) V t) ≤ area Ω P t :=
  (piece_area Ω V t).le.trans (Cech.mono le_rfl i t)

def narrowTo (i : Open.up L V ≤ P) (x : Co M Ω P l n) :
    Co (Open.restrict L M) (pieces L Ω) V l n :=
  fun t => rst M (piece_le i Ω t) (x t)

theorem narrow_bijective (e : Open.up L V = P) :
    Function.Bijective (narrowTo (M := M) (Ω := Ω) (l := l) (n := n) e.le) := by
  have h (t : Pick l n) : area Ω P t ≤ Open.up L (area (pieces L Ω) V t) := by
    rw [piece_area,e]
  let lift (x : Co (Open.restrict L M) (pieces L Ω) V l n) : Co M Ω P l n :=
    fun t => rst M (h t) (x t)
  refine Function.bijective_iff_has_inverse.mpr ⟨lift,?_,?_⟩
  · intro x
    funext t
    exact (rst_rst M (h t) (piece_le e.le Ω t) (x t)).trans (rst_id _ _)
  · intro x
    funext t
    exact (rst_rst M (piece_le e.le Ω t) (h t) (x t)).trans (rst_id _ _)
end Oka.Grauert.Perfect
