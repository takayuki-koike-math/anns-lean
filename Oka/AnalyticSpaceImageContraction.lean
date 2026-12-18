module

public import Oka.AnalyticSpaceImageDifference
public import Oka.AnalyticSpaceImmersionKernel

/-! Computing the pulled-back proper image along a closed immersion by simultaneous contraction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (h : IsProperMap f.base)

def contraction (f : X ⟶ Y) (y : Y) (I : Ideal (Y.LocalRing y)) : Ideal (Y.LocalRing y) :=
  ⨅ (x : X) (e : f.base x = y), (I.map (f.atPoint x e)).comap (f.atPoint x e)

theorem contraction_iff (f : X ⟶ Y) (y : Y) (I : Ideal (Y.LocalRing y)) (u : Y.LocalRing y) :
    u ∈ contraction f y I ↔
      ∀ (x : X) (e : f.base x = y), f.atPoint x e u ∈ I.map (f.atPoint x e) := by
  simp only [contraction,Ideal.mem_iInf,Ideal.mem_comap]

theorem le_contraction (f : X ⟶ Y) (y : Y) (I : Ideal (Y.LocalRing y)) :
    I ≤ contraction f y I := fun _ hs => (contraction_iff _ _ _ _).mpr fun _ _ =>
  Ideal.mem_map_of_mem _ hs

theorem contraction_mono (f : X ⟶ Y) (y : Y) {I J : Ideal (Y.LocalRing y)} (t : I ≤ J) :
    contraction f y I ≤ contraction f y J := fun _ hs => (contraction_iff _ _ _ _).mpr fun x e =>
  Ideal.map_mono t ((contraction_iff _ _ _ _).mp hs x e)

theorem contraction_bot (f : X ⟶ Y) (h : IsProperMap f.base) (y : Y) :
    contraction f y ⊥ = equations f y := by
  ext s
  simp only [contraction_iff,Ideal.map_bot,Submodule.mem_bot,over f h]

variable (a : ClosedImmersion k)
include sq a

theorem quotient_kernel (w : W) {z : Z} (_e : g.base w = z)
    (p : f.base (j.base w) = k.base z) : RingHom.ker (j.stalkMap w) =
      Ideal.map (f.atPoint (j.base w) p) (RingHom.ker (k.stalkMap z)) := by
  rw [a.kernel_pullback sq,← a.defining_kernel]
  have d (x : X) {y : Y} (t : f.base x = y) :
      (a.inverse f).ideal x = Ideal.map (f.atPoint x t) (a.defining.ideal y) := by
    subst y
    rfl
  exact d _ _

theorem quotient_iff (w : W) {z : Z} (e : g.base w = z)
    (p : f.base (j.base w) = k.base z) (s : Y.LocalRing (k.base z)) :
    g.atPoint w e (k.stalkMap z s) = 0 ↔
      f.atPoint (j.base w) p s ∈ Ideal.map (f.atPoint (j.base w) p) (RingHom.ker (k.stalkMap z)) := by
  rw [← quotient_kernel sq a w e p,RingHom.mem_ker]
  exact ((at_comp g k w e rfl (congrArg k.base e) s).symm.trans
    ((DFunLike.congr_fun (at_equal sq.w w p (congrArg k.base e)).symm s).trans
      (at_comp j f w rfl p p s))).congr_left

include h in
theorem comap_eq (z : Z) :
    (equations g z).comap (k.stalkMap z) =
      contraction f (k.base z) (RingHom.ker (k.stalkMap z)) := by
  ext s
  rw [Ideal.mem_comap,over g (BaseChange.proper sq h),contraction_iff]
  constructor
  · intro t x p
    obtain ⟨w,rfl,e⟩ := BaseChange.pair sq x z p
    exact (quotient_iff sq a w e p s).mp (t w e)
  intro t w e
  have p : f.base (j.base w) = k.base z := (base_apply sq.w w).trans (congrArg k.base e)
  exact (quotient_iff sq a w e p s).mpr (t _ p)
end ProperImage
end Oka.Grauert.AnalyticSpace
