module

public import Oka.GlobalZerosCriterion

/-! For locally nilpotent thickenings, the second obstruction is a globally nonnilpotent section that vanishes on the reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B)
variable {J : Type} [Fintype J]

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include H hs

theorem downstairs (h : Principal D) : Principal (unthick B) := by
  intro f g k
  obtain ⟨x,rfl⟩ := D.map_surjective H hs f
  obtain ⟨y,rfl⟩ := D.map_surjective H hs g
  obtain ⟨n,hn,hv⟩ := h x y k
  exact ⟨n,hn,by rw [← map_pow]; exact map_dvd _ hv⟩

include b

theorem all_of_nil (d : DiscreteTopology Y) (k : Nil D) : AllFinite D := by
  let _ := Adic.ring D
  unfold AllFinite
  dsimp only
  intro J _ f
  refine le_antisymm (radical_le D f) ?_
  intro g hg
  let t (j) := D.map ⊤ (f j)
  have he : D.map ⊤ g ∈ ideal t :=
    (discrete b H d t).ge (show D.map ⊤ g ∈ vanishingIdeal (unthick B) t from hg)
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
  choose s hs' using fun j => D.map_surjective H hs (a j)
  have hx : ∑ j, s j * f j ∈ ideal f :=
    Ideal.mem_span_range_iff_exists_fun.mpr ⟨s,rfl⟩
  refine up_to_nil (D.map ⊤) (fun z hz => k z hz) (ideal f) (n := 1) ?_ hx
  simp only [pow_one,map_sum,map_mul,hs']
  exact ha.symm

theorem thick_iff : AllFinite D ↔ DiscreteTopology Y ∧ Nil D := by
  refine ⟨fun h => ?_,fun k => all_of_nil D b H hs k.1 k.2⟩
  have h' := finite_implies D h
  exact ⟨(principal_iff b H).mp (downstairs D H hs h'),nil_needed D h'⟩

theorem principal_all : Principal D ↔ AllFinite D :=
  ⟨fun h => all_of_nil D b H hs ((principal_iff b H).mp (downstairs D H hs h)) (nil_needed D h),
    finite_implies D⟩

omit b H hs [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem kernel_eq : vanishingIdeal D (single (0 : Coeff S ⊤)) = RingHom.ker (D.map ⊤) := by
  ext z
  constructor
  · intro h
    apply RingHom.mem_ker.mpr
    apply B.ext
    intro y
    rw [map_zero]
    exact h y.val (fun _ => by simp [single,Parameter.value,Functions.val])
  intro h y _
  simp [Parameter.value,Functions.val,RingHom.mem_ker.mp h]
end Oka.Grauert.GlobalZeros
