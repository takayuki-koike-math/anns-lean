module

public import Oka.GrauertRelative

/-! On a one-point base finite generation on global sections suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
open Stein Stein.Thickening
variable {B : Functions Y} [Subsingleton Y]


theorem point_top (h : p ∈ U) : U = ⊤ :=
  eq_top_iff.mpr fun x _ => Subsingleton.elim p x ▸ h

theorem point_field (b : B.Calculus) (p : Y) : IsNoetherianRing B.Global := by
  let e : B.Global →+* ℂ := B.ev ⟨p,trivial⟩
  have inj : Function.Injective e := by
    intro s t h
    exact B.ext fun x => by rw [Subsingleton.elim x (⟨p,trivial⟩ : (⊤ : Opens Y))]; exact h
  have sur : Function.Surjective e := by
    intro z
    obtain ⟨s,hs⟩ := b (I := Empty) Empty.elim ⊤ (fun _ => z) (fun _ _ => analyticAt_const)
    exact ⟨s,hs _⟩
  let i := RingEquiv.ofBijective e ⟨inj,sur⟩
  exact isNoetherianRing_of_surjective ℂ _ i.symm.toRingHom i.symm.surjective

theorem point_relations [Fintype I] (s : I → Sec M U) (hp : p ∈ U)
    (h : IsNoetherianRing (Coeff R ⊤)) :
    Solved R U p I (fun i => Equation M s i) := by
  obtain rfl := (point_top hp).symm
  let K : Submodule (Coeff R ⊤) (I → Coeff R ⊤) :=
    { carrier := {a | Equation M s le_rfl a}
      zero_mem' := by simp [Equation]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq,Equation,Pi.add_apply,add_smul,Finset.sum_add_distrib] at *
        rw [ha,hb,zero_add]
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_ofPred_eq,Equation,Pi.smul_apply,smul_assoc,← Finset.smul_sum] at *
        rw [ha,smul_zero] }
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian K
  have he : Submodule.span (Coeff R ⊤) (Set.range (fun j : t => j.val)) = K := by
    rw [show Set.range (fun j : t => j.val) = (↑t : Set _) from Set.ext fun x =>
      ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩]; exact ht
  refine ⟨⊤,le_rfl,hp,t,inferInstance,fun j => j.val,fun j => ?_,?_⟩
  · change j.val ∈ K
    rw [← ht]
    exact Submodule.subset_span j.property
  intro W i a ha x hx
  obtain rfl := (point_top hx).symm
  have h' : a ∈ K := ha
  rw [← he] at h'
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h'
  refine ⟨⊤,le_rfl,hx,b,fun u => ?_⟩
  simpa only [ρ_id,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hb u

theorem point_coherent (h : IsNoetherianRing (Coeff R ⊤))
    (g : ∃ s : Set (Sec M ⊤), s.Finite ∧ ∀ x, x ∈ Submodule.span (Coeff R ⊤) s) :
    Coherent R M := by
  constructor
  · apply finite_of
    intro p
    obtain ⟨s,hs,hg⟩ := g
    let _ := hs.fintype
    refine ⟨⊤,trivial,s,inferInstance,fun j => j.val,?_⟩
    intro W i t x hx
    obtain rfl := (point_top hx).symm
    refine ⟨⊤,le_rfl,hx,?_⟩
    simp only [spanAt,rst_id,Subtype.range_coe]
    exact hg t
  · intro V n φ
    apply kernel_of_solved
    exact fun _ hp => point_relations _ hp h

end Oka.Grauert
