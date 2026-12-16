module

public import Oka.PushSections

/-! Uniform local spans on the base from spans on the source and the finite ring extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of X)} {S : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D A B : Opens X} {M : SheafOfModules R}

variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
local notation "N" => push σ (SheafOfModules.unit R)

theorem simultaneous_span (hS : (N).IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (K : Type) (_ : Fintype K) (B : K → Coeff R (pre f V)),
    ∀ {L : Type} [Fintype L] (W : Opens Y) (i : W ≤ V)
      (t : L → Coeff R (pre f W)) (q : Y), q ∈ W →
      ∃ (T : Opens Y) (j : T ≤ W), q ∈ T ∧
        ∃ a : L × K → Coeff S T, ∀ l, (∑ k, pull σ T (a (l,k)) *
          ρ R (pre_le f (j.trans i)) (B k)) = ρ R (pre_le f j) (t l) := by
  obtain ⟨V,hpV,K,fk,B,hB⟩ := base_span σ hS p
  refine ⟨V,hpV,K,fk,B,?_⟩
  intro L _ W i t q hq
  choose D j hqD a ha using fun l => hB W i (t l) q hq
  let T : Opens Y := W ⊓ ⟨⋂ l, (D l : Set Y),isOpen_iInter_of_finite fun l => (D l).isOpen⟩
  have hr : T ≤ W := inf_le_left
  have r (l) : T ≤ D l := fun _ hx => mem_iInter.mp hx.2 l
  refine ⟨T,hr,⟨hq,mem_iInter.mpr hqD⟩,fun z => ρ S (r z.1) (a z.1 z.2),?_⟩
  intro l
  have he := congrArg (ρ R (pre_le f (r l))) (ha l)
  simp only [map_sum,map_mul,rr] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro k _
  rw [pull_res]

variable [T2Space X]

theorem push_family (h : FiniteOver f) (hS : (N).IsFiniteType)
    (P : Family M (pre f U) I) (hP : P.Finite) (p : Y) (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (_ : p ∈ V) (J : Type) (_ : Fintype J)
      (G : J → I → Sec M (pre f V)), (∀ l, P.ok (pre_le f i) (G l)) ∧
    ∀ (W : Opens Y) (j : W ≤ V) (a : I → Sec M (pre f W)), P.ok (pre_le f (j.trans i)) a →
      ∀ q ∈ W, ∃ (T : Opens Y) (k : T ≤ W), q ∈ T ∧
        ∃ b : J → Coeff S T, ∀ u, (∑ l, pull σ T (b l) •
          rst M (pre_le f (k.trans j)) (G l u)) = rst M (pre_le f k) (a u) := by
  obtain ⟨V,i,hpV,L,fl,H,hH⟩ := fibre_basis P hP h hp
  obtain ⟨V',hpV',K,fk,B,hB⟩ := simultaneous_span σ hS p
  let A := V ⊓ V'
  have r : A ≤ V := inf_le_left
  have r' : A ≤ V' := inf_le_right
  let G (l : L × K) (u : I) := ρ R (pre_le f r') (B l.2) •
    rst M (pre_le f r) (H l.1 u)
  refine ⟨A,r.trans i,⟨hpV,hpV'⟩,L × K,inferInstance,G,?_,?_⟩
  · intro l
    exact P.scale _ (P.cut (hH.1 l.1) (pre_le f r))
  · intro W j a ha q hq
    obtain ⟨T,t,hqT,b,hb⟩ := fibre_combination (i := i) h P hH (j.trans r) a ha hq
    obtain ⟨D,d,hqD,c,hc⟩ := hB T (t.trans (j.trans r')) b q hqT
    refine ⟨D,d.trans t,hqD,c,?_⟩
    intro u
    have he := congrArg (rst M (pre_le f d)) (hb u)
    simp only [rst_sum,rst_smul,rst_rst] at he
    refine Eq.trans ?_ he
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l _
    rw [← hc,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [G,rst_smul,rst_rst,rr,mul_smul]

end Oka.Transfer
