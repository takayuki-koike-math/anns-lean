module

public import Oka.LocalDimensionOpen
public import Oka.AnalyticDimensionLocus
public import Oka.GrauertLocalPair

/-! Fibre-dimension strata and target jumping sets in terms of the reduced germs of any ambient function sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}

def stratum (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (E : Set X) (q : ℕ) :=
  {x ∈ E | q ≤ localDim A (E ∩ Fiber f (f x)) x}

def jump (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (E : Set X) (q : ℕ) :=
  f '' stratum A f E q

theorem jump_zero (a : Atlas A) (f : TopCat.of X ⟶ TopCat.of Y) (E : Set X) :
    jump A f E 0 = f '' E := by
  have e : stratum A f E 0 = E := by
    refine Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx,?_⟩
    obtain ⟨d,v⟩ := localDim_finite a (show x ∈ E ∩ Fiber f (f x) from ⟨hx,rfl⟩)
    rw [v,Nat.cast_le]
    exact Nat.zero_le _
  rw [jump,e]

theorem not_jump (a : Atlas A) (f : TopCat.of X ⟶ TopCat.of Y) (E : Set X) (y : Y) (q : ℕ) :
    y ∉ jump A f E (q+1) ↔ Bounded A (E ∩ Fiber f y) q := by
  constructor
  · intro l x hx
    obtain ⟨u,k⟩ := hx
    change f x = y at k
    subst y
    obtain ⟨d,v⟩ := localDim_finite a (show x ∈ E ∩ Fiber f (f x) from ⟨u,rfl⟩)
    rw [v,Nat.cast_le]
    by_contra! t
    exact l ⟨x,⟨u,(Nat.cast_le.mpr t).trans v.symm.le⟩,rfl⟩
  rintro b ⟨x,hx,rfl⟩
  exact (Nat.lt_succ_self q).not_ge (Nat.cast_le.mp (hx.2.trans (b x ⟨hx.1,rfl⟩)))

theorem stratum_source (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y)
    (E : Set X) (U : Opens X) (q : ℕ) :
    stratum (onOpen A U) (inclusion U ≫ f) (Subtype.val ⁻¹' E) q =
      Subtype.val ⁻¹' stratum A f E q := by
  ext z
  exact and_congr_right fun _ =>
    (show (q : WithBot ℕ∞) ≤ localDim (onOpen A U) (Subtype.val ⁻¹' (E ∩ Fiber f (f z.val))) z ↔
        q ≤ localDim A (E ∩ Fiber f (f z.val)) z.val by rw [localDim_restrict])

theorem stratum_target (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y)
    (E : Set X) (V : Opens Y) (q : ℕ) :
    stratum (onOpen A (pre f V)) (part f V) (Subtype.val ⁻¹' E) q =
      Subtype.val ⁻¹' stratum A f E q := by
  ext z
  have e : Fiber (part f V) (part f V z) = Subtype.val ⁻¹' Fiber f (f z.val) := by
    ext w
    exact Subtype.ext_iff
  change (_ ∧ _ ≤ localDim _ (_ ∩ Fiber _ _) z) ↔ (_ ∧ _)
  rw [e,← preimage_inter,localDim_restrict]
  rfl
end Oka.Grauert.LocalDimension
