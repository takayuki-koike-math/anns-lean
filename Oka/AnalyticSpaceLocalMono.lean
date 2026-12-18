module

public import Oka.AnalyticSpaceDiagonalNeighbourhood
public import Oka.AnalyticSpaceUnramifiedStalk
public import Oka.AnalyticSpaceFibreExistence
public import Oka.AnalyticSpaceUnitMono

/-! Every unramified point has a neighbourhood on which the morphism is a categorical monomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticChart
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}

open OpenPart

def MonoAt (f : X ⟶ Y) (x : X) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ Mono (inclusion U ≫ f)

theorem UnramifiedAt.monoAt {f : X ⟶ Y} (h : UnramifiedAt f x) : MonoAt f x := by
  have sq := FibreProduct.square f f
  obtain ⟨w,p,q⟩ := BaseChange.pair sq x x rfl
  exact Diagonal.mono_near sq p q (near_of_data (h.cancel p q sq.w))

theorem MonoAt.restrict {f : X ⟶ Y} {U V : Opens X}
    (h : Mono (inclusion U ≫ f)) (i : V ≤ U) : Mono (inclusion V ≫ f) := by
  let _ := (restrict_open i).mono
  rw [← restrict_comp i,Category.assoc]
  infer_instance

theorem MonoAt.open_locus (f : X ⟶ Y) : IsOpen {x : X | MonoAt f x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U,h,t⟩
  exact Filter.mem_of_superset (U.isOpen.mem_nhds h) (fun _ k => ⟨U,k,t⟩)

theorem mono_iff_injective_monoAt (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.base ∧ ∀ x, MonoAt f x := by
  constructor
  · intro m
    exact ⟨UnitMap.injective f,fun _ => ⟨⊤,trivial,inferInstance⟩⟩
  rintro ⟨i,t⟩
  constructor
  intro W p q e
  apply OpenPart.local_ext
  intro w
  have a : ∀ z : W, p.base z = q.base z := fun z => i (base_apply e z)
  obtain ⟨U,h,m⟩ := t (p.base w)
  let V := pre p.base U
  let j := inclusion V
  have b (z : V) : (j ≫ p).base z ∈ U := z.property
  have c (z : V) : (j ≫ q).base z ∈ U := show q.base z.val ∈ U from (a z.val) ▸ (show p.base z.val ∈ U from z.property)
  have r : lift U (j ≫ p) b = lift U (j ≫ q) c := by
    apply (cancel_mono (inclusion U ≫ f)).mp
    rw [← Category.assoc,← Category.assoc,lift_comp,lift_comp,Category.assoc,Category.assoc,e]
  exact ⟨V,h,(lift_comp U (j ≫ p) b).symm.trans
    ((congrArg (· ≫ inclusion U) r).trans (lift_comp _ _ _))⟩
end Oka.Grauert.AnalyticSpace
