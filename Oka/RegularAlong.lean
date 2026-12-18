module

public import Oka.RegularSupport
public import Oka.RegularRelative

/-! Only regularity on the given fibre is needed, even for positive-dimensional fibres. Flatness here is flatness over the target local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

variable (d : ℂ →+* Coeff R ⊤)

def Along (l : List (Coeff S ⊤)) : Prop :=
  ∀ x, f x = p → WeakOver u M d x l

def FlatAlong : Prop :=
  ∀ x, f x = p → FlatOver u M d x

theorem along_cons :
    Along u M p d (z :: l) ↔
      (∀ x, f x = p → Function.Injective (scale T d M x (pull u.σ ⊤ z))) ∧
        Along u (fibre u M z) p d l := by
  simp only [Along,over_iff,source_cons,forall_and]

theorem along_regular (h : RegularOn u M l) : Along u M p d l :=
  fun x _ => (regular_iff u M d).mp h x

theorem along_flat (h : FlatAlong u M p d) (r : BaseRegular D p l) :
    Along u M p d l :=
  fun x hx => weak_of_flat u M d x (h x hx) (hx.symm ▸ r)

theorem flat_along_iff :
    FlatAlong u M p d ↔ ∀ x ∈ moduleSupport M, f x = p → FlatOver u M d x := by
  refine ⟨fun h x _ => h x,fun h x e => ?_⟩
  by_cases hx : x ∈ moduleSupport M
  · exact h x hx e
  let _ := StalkRing.ring D (f x)
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  have := Principal.off_stalk d x hx
  exact inferInstanceAs (Module.Flat (stalk S (f x)) (G d M x))

variable [T2Space Y] [LocallyCompactSpace Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
include hf hM

theorem resolves_along (h : Along u M p d l) : Resolves u M c p l := by
  induction l generalizing M with
  | nil => exact trivial
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := (along_cons u M p d).mp h
    exact (resolves_cons u M c p).mpr ⟨factor_of_stalks u c p d hf hM hz,
      ih _ (hf.mono (fibre_support u M z)) (fibre_coherent u M z hM) hl⟩

theorem resolves_flat (h : FlatAlong u M p d) (r : BaseRegular D p l) :
    Resolves u M c p l :=
  resolves_along u M c p d hf hM (along_flat u M p d h r)
end Oka.Grauert.RegularSequence
