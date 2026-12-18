module

public import Oka.PerfectVariation
public import Oka.GrauertCycles
public import Oka.GrauertSchwartz
public import Oka.GrauertDescent
public import Oka.AnalyticRelators

/-! Lift a finite generating family for homology; equality of classes gives local boundaries. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T O : Opens Y} {p : Y} {I J L K : Type}
variable {M N A B D E : SheafOfModules.{0} R}
variable {b : A ⟶ B} {d : B ⟶ D} {e : D ⟶ E}
variable {P : Columns D U J} {i : V ≤ U} {Q : Columns B V P.I}

theorem cl_difference (H : Model b d M O) (v : V ≤ O)
    (x y : Sec B V) (hx : action d V x = 0) (hy : action d V y = 0) :
    H.cl v x hx = H.cl v y hy ↔ lifts b (x-y) := by
  let g : Bool → Sec B V := fun i => cond i y x
  let a : Row R Bool V := fun i => cond i (-1) 1
  have hg : ∀ i, action d V (g i) = 0 := by
    intro i
    cases i
    · exact hx
    · exact hy
  have expand {C : SheafOfModules.{0} R} (f : Bool → Sec C V) :
      lin f le_rfl a = f false - f true := by
    simp [lin,a,rst_id,sub_eq_add_neg,add_comm]
  have hz : action d V (lin g le_rfl a) = 0 := by
    rw [expand,map_sub,hg,hg,sub_zero]
  have eq : lin g le_rfl a = x-y := expand g
  rw [← eq,← H.exact v _ hz]
  rw [show H.cl v (lin g le_rfl a) hz = _ from H.sum v g hg le_rfl a hz,
    expand,sub_eq_zero]
  rfl

def CycleGenerators (b : A ⟶ B) (d : B ⟶ D) [Fintype I] (g : I → Sec B V) : Prop :=
  (∀ l, action d V (g l) = 0) ∧
    ∀ {W : Opens Y} (j : W ≤ V) (x : Sec B W), action d W x = 0 →
      ∀ q ∈ W, ∃ (T : Opens Y) (k : T ≤ W), q ∈ T ∧ ∃ (a : Row R I T) (y : Sec A T),
        rst B k x = action b T y + lin g (k.trans j) a

theorem cycle_generators (H : Model b d M O) (hM : Coherent R M) (u : U ≤ O) (hp : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (_ : p ∈ V) (I : Type) (_ : Fintype I)
      (g : I → Sec B V), CycleGenerators b d g := by
  obtain ⟨Z,hz,I,fI,s,hs⟩ := generating hM.1 p
  have h₀ : p ∈ U ⊓ Z := ⟨hp,hz⟩
  have l : U ⊓ Z ≤ O := inf_le_left.trans u
  choose L j hj x hx ex using fun i => H.onto l (rst M inf_le_right (s i)) p h₀
  obtain ⟨V,k,hv,v⟩ := refine_all h₀ hj
  let g := fun i => rst B (v i) (x i)
  have hg : ∀ i, action d V (g i) = 0 := by
    intro i
    unfold g
    rw [action_res,hx,rst_zero]
  have eg : (fun i => H.cl (k.trans l) (g i) (hg i)) =
      fun i => rst M (k.trans inf_le_right) (s i) := by
    funext i
    exact (H.res ((j i).trans l) (v i) _ (hx i) _).trans (by rw [ex,rst_rst,rst_rst])
  refine ⟨V,k.trans inf_le_left,hv,I,fI,g,hg,?_⟩
  intro W m w hw q hq
  obtain ⟨T,t,ht,a,ha⟩ := Generates.expand (hs.cut (k.trans inf_le_right)) m
    (H.cl (m.trans (k.trans l)) w hw) q hq
  have z₁ : action d T (rst B t w) = 0 := by rw [action_res,hw,rst_zero]
  have z₂ : action d T (lin g (t.trans m) a) = 0 := by
    rw [lin_act,show (fun i => action d V (g i)) = 0 from funext hg]
    simp [lin]
  have h := (cl_difference H ((t.trans m).trans (k.trans l)) _ _ z₁ z₂).mp (by
    rw [H.res (m.trans (k.trans l)) t _ hw,H.sum (k.trans l) _ hg,eg]
    exact ha.symm)
  obtain ⟨F,r,hf,y,hy⟩ := h q ht
  refine ⟨F,r.trans t,hf,cut r a,y,?_⟩
  rw [hy,← lin_cut _ (t.trans m),← rst_add,sub_add_cancel,rst_rst]
end Oka.Grauert.Perfect
