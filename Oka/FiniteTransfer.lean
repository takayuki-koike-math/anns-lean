module

public import Oka.PushEquations

/-! Coherent direct images along a closed map with finite fibres once the pushed ring is coherent. -/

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

variable [T2Space X]

theorem push_solved (h : FiniteOver f) (hS : Coherent S (N)) (hM : Coherent R M)
    [Fintype I] (s : I → Sec (push σ M) U) (p : Y) (hp : p ∈ U) :
    Solved S U p I (fun i => Equation (push σ M) s i) := by
  let t (u) := upstairs σ M U (s u)
  obtain ⟨V,i,hpV,L,fl,G,hG,hgen⟩ :=
    push_family σ h hS.1 _ (relations_finite hM t) p hp
  let B : L → I → Coeff R (pre f V) := G
  obtain ⟨W,j,hpW,K,fk,A,hA,hspan⟩ := solved_all (N) hS (block σ B) p hpV
  refine ⟨W,j.trans i,hpW,K,fk,fun k u => A k (.inl u),?_,?_⟩
  · intro k
    apply (equation_push σ s _ _).mpr
    exact equation_combine t (pre_le f i) B hG (pre_le f j) _
      (fun l => pull σ W (A k (.inr l))) (fun u => (block_iff σ B u j (A k)).mp (hA k u))
  · intro T r a ha q hq
    have he := (equation_push σ s _ _).mp ha
    obtain ⟨D,d,hqD,b,hb⟩ := hgen T (r.trans j) (fun u => pull σ T (a u)) he q hq
    let c := Sum.elim (fun u => ρ S d (a u)) b
    have hc : ∀ u, Equation (N) (block σ B u) (d.trans (r.trans j)) c := by
      intro u
      apply (block_iff σ B u _ c).mpr
      change _ = pull σ D (ρ S d (a u))
      rw [← pull_res]
      exact hb u
    obtain ⟨A',e,hqA',v,hv⟩ := hspan D (d.trans r) c hc q hqD
    refine ⟨A',e.trans d,hqA',v,?_⟩
    intro u
    exact (hv (.inl u)).trans (rr e d (a u))

/-- Transfer of coherence for a finite ringed map. In the analytic application,
the non-formal input is coherence of the direct image of the structure sheaf. -/
theorem push_coherent (h : FiniteOver f) (hS : Coherent S (N)) (hM : Coherent R M) :
    Coherent S (push σ M) := by
  refine ⟨push_finite σ h hS.1 hM.1,?_⟩
  intro U n φ
  exact kernel_of_solved _ U φ (fun p hp => push_solved σ h hS hM _ p hp)

end Oka.Transfer
