module

public import Oka.PushFamilies

/-! Finite-type pushforwards and a uniform spanning family for all relations with coefficients upstairs. -/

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

def allSections (M : SheafOfModules R) (D : Opens X) : Family M D Unit where
  ok _ _ := True
  zero _ := trivial
  scale _ _ := trivial
  cut _ _ := trivial
  local_ok := by intros; trivial

theorem all_finite (hM : M.IsFiniteType) (D : Opens X) : (allSections M D).Finite := by
  intro x hx
  obtain ⟨V,hxV,L,fl,s,hs⟩ := getSections M hM x
  let A := V ⊓ D
  have ha : A ≤ V := inf_le_left
  refine ⟨A,inf_le_right,⟨hxV,hx⟩,L,fl,fun l _ => rst M ha (s l),fun _ => trivial,?_⟩
  intro B j t _ q hq
  obtain ⟨T,k,r,hqT,b,hb⟩ := hs B (j.trans ha) (t ()) q hq
  refine ⟨T,k,hqT,b,?_⟩
  intro u
  simp only [rst_rst]
  exact hb

theorem push_finite [T2Space X] (h : FiniteOver f) (hS : (N).IsFiniteType)
    (hM : M.IsFiniteType) : (push σ M).IsFiniteType := by
  apply isFiniteType_of_generators
  intro p
  obtain ⟨V,_,hpV,L,fl,G,_,hG⟩ := push_family σ h hS _ (all_finite hM (pre f ⊤)) p trivial
  let s (l : L) := (upstairs σ M V).symm (G l ())
  suffices hspan : ∀ (W : Over V) (t : Sec (push σ M) W.left) (q : Y), q ∈ W.left →
      ∃ (T : Over V) (g : T ⟶ W), q ∈ T.left ∧
        res (push σ M) g.left t ∈ Submodule.span (S.obj.obj (op T.left))
          (Set.range (fun l => res (push σ M) T.hom (s l))) from
    ⟨V,hpV,generatingSections_over_of_locally_span (push σ M) V s hspan,
      { finite := inferInstanceAs (Finite L) }⟩
  intro W t q hq
  obtain ⟨T,k,hqT,b,hb⟩ := hG W.left W.hom.le (fun _ => upstairs σ M W.left t) trivial q hq
  let A : Over V := Over.mk (homOfLE (k.trans W.hom.le))
  let g : A ⟶ W := Over.homMk (homOfLE k)
  refine ⟨A,g,hqT,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b,?_⟩⟩
  apply (upstairs σ M T).injective
  rw [map_sum]
  exact hb ()

variable [Fintype I]

def relations (M : SheafOfModules R) (s : I → Sec M D) :
    Family (SheafOfModules.unit R) D I where
  ok i a := Equation M s i a
  zero _ := by simp [Equation]
  scale := by
    intro A i a b ha
    change Equation M s i (fun u => b * (show Coeff R A from a u))
    unfold Equation at ha ⊢
    simp only [mul_smul,← Finset.smul_sum,ha,smul_zero]
  cut := by
    intro A B i a ha j
    exact Equation.restrict M ha j
  local_ok := by
    intro A i a L B j hc hb
    unfold Equation
    apply local_eq M j hc
    intro l
    simp only [rst_sum,rst_smul,rst_rst,rst_zero]
    exact hb l

theorem relations_finite (hM : Coherent R M) (s : I → Sec M D) :
    (relations M s).Finite := by
  intro x hx
  obtain ⟨A,i,hxA,L,fl,G,hG,hgen⟩ := solved M D hM s x hx
  exact ⟨A,i,hxA,L,fl,G,hG,hgen⟩

end Oka.Transfer
