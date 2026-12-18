module

public import Oka.SubspaceSaturated

/-! The iterated quotient by a finite list kills precisely the expected products on global sections of a coherent sheaf over a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (M) (l : List (Coeff S ⊤))

theorem times_top (z : Coeff S ⊤) (s : Sec M ⊤) :
    action (Parameter.times D M z) ⊤ s = z • s := by
  change ρ S le_rfl z • s = _
  rw [ρ_id]

theorem annihilated :
    Adic.ideal l • (⊤ : Submodule (Coeff S ⊤) (Sec M ⊤)) ≤
      LinearMap.ker (action (Adic.π D M l) ⊤) := by
  apply Submodule.smul_le.mpr
  intro z hz s _
  rw [LinearMap.mem_ker]
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rw [← times_top D M x,action_comp,Adic.π_kills D M hx]
    rfl
  | zero => rw [zero_smul,map_zero]
  | add x y _ _ hx hy => rw [add_smul,map_add,hx,hy,zero_add]
  | smul r x _ hx => rw [smul_assoc,map_smul,hx,smul_zero]

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (k : Coherent S M)
include H k

theorem cut_kernel :
    LinearMap.ker (action (Adic.π D M l) ⊤) =
      Adic.ideal l • (⊤ : Submodule (Coeff S ⊤) (Sec M ⊤)) := by
  apply le_antisymm _ (annihilated D M l)
  induction l generalizing M with
  | nil =>
    intro x hx
    exact (show x = 0 from hx).symm ▸ Submodule.zero_mem _
  | cons z l ih =>
    intro x hx
    let K := Parameter.modBy D M z
    let a : M ⟶ K := cokernel.π (Parameter.times D M z)
    have f : Coherent S K := cokernel_coherent _ k.1 k
    have ha := (Generation.epi_iff a D H k f).mp (by unfold a; infer_instance)
    have r : Submodule.map (action a ⊤)
        (Adic.ideal l • (⊤ : Submodule (Coeff S ⊤) (Sec M ⊤))) =
        Adic.ideal l • (⊤ : Submodule (Coeff S ⊤) (Sec K ⊤)) := by
      rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr ha]
    have e : action a ⊤ x ∈ Adic.ideal l • (⊤ : Submodule (Coeff S ⊤) (Sec K ⊤)) := by
      apply ih K f
      rw [LinearMap.mem_ker,action_comp]
      exact hx
    rw [← r] at e
    obtain ⟨v,hv,d⟩ := e
    have t : action a ⊤ (x-v) = 0 := by rw [map_sub,d,sub_self]
    obtain ⟨y,hy⟩ := (Generation.coker (Parameter.times D M z) D H k k (x-v)).mpr t
    have o : Adic.ideal l ≤ Adic.ideal (z :: l) :=
      Ideal.span_le.mpr (fun w hw => Ideal.subset_span (List.mem_cons_of_mem z hw))
    rw [← sub_add_cancel x v,← hy,times_top]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul
      (Ideal.subset_span List.mem_cons_self) Submodule.mem_top)
      (Submodule.smul_mono o le_rfl hv)
end Oka.Grauert.Restriction
