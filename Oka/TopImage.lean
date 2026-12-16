module

public import Oka.TopChange

/-! Simultaneous base change for the zeroth or higher direct image at the last Čech degree. The linear equivalence also matches representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
variable {D E L : SheafOfModules.{0} R} {a : D ⟶ E} {d : E ⟶ L}


theorem act_back (e : M ≅ N) (s : Sec M U) : action e.inv U (action e.hom U s) = s := by
  rw [action_comp,e.hom_inv_id]
  rfl

def Model.transport (F : Model a d M U) (e : M ≅ N) : Model a d N U where
  cl i x h := action e.hom _ (F.cl i x h)
  onto i s p hp := by
    obtain ⟨W,j,hw,x,h,he⟩ := F.onto i (action e.inv _ s) p hp
    exact ⟨W,j,hw,x,h,by rw [he,← action_res]; exact act_back e.symm _⟩
  res i j x h h' := by rw [F.res,action_res]
  sum i w hw j c h := by rw [F.sum i w hw,lin_act]
  boundary i x y h h' he := by rw [F.boundary i x y h h' he]
  exact i x h := by
    rw [← F.exact i x h]
    exact ⟨fun he => by rw [← act_back e (F.cl i x h),he,map_zero],
      fun he => by rw [he,map_zero]⟩

end

open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech SiteSections
variable {M N L : SheafOfModules.{0} A.R}
variable (g : Map A B f) (C : PairCover A f p) {n q : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
open Montel AtPoint
variable (b : Atlas B) (hM : Coherent A.R M)
variable {P Q T : SheafOfModules.{0} B.R}

include b in
def imageCalc (h : Coherent A.R M) (q : ℕ) : Calc g C M q (imageModule g q M) :=
  (calculation g C b h q).transport (Cech.iso g.ringMap (injectiveResolution M) q).symm

include b hM in
theorem top_base_change (e : C.s.card ≤ q+1) (l : List B.Global) :
    ∃ i : G (Cuts.modList (imageModule g q M) l) p ≃ₗ[K B]
      G (imageModule g q (AtPoint.upstairs g l M)) p, ∀ x,
      i (morph p (Cuts.toMod _ l) (topMap g C e (imageCalc g C b hM q) x)) =
        topMap g C e (imageCalc g C b (Cuts.coherent hM (l.map (scalar g))) q)
          (send g C (reduce g l M) _ x) :=
  top_change g C b hM e l (imageCalc g C b hM q)
    (imageCalc g C b (Cuts.coherent hM _) q)

variable (sm : Smooth A) (a : Atlas A) (bc : B.Calculus) (hf : IsProperMap f)

include b hM sm a bc hf in
theorem top_small (e : C.s.card ≤ q+1) (l : List B.Global) {Z : Set Y}
    (hz : Z.Finite) (hs : ∀ y ∉ Z, ∃ z ∈ l, B.val z y ≠ 0) :
    Small (Cuts.modList (imageModule g q M) l) p := by
  let D := AtPoint.upstairs g l M
  have hD : Coherent A.R D := Cuts.coherent hM _
  have ht : ZeroOn D (pre f ⟨Zᶜ,hz.isClosed.isOpen_compl⟩) := by
    apply Cuts.support a
    intro x hx
    obtain ⟨z,hl,hn⟩ := hs (f x) hx
    exact ⟨_,List.mem_map_of_mem hl,fun he => hn ((g.ev z ⟨x,trivial⟩).symm.trans he)⟩
  obtain ⟨i,_⟩ := top_change g C b hM e l (imageCalc g C b hM q) (calculation g C b hD q)
  have h := (small_image g (injectiveResolution D) sm a bc hf hD hz ht q p).map i.symm.toLinearMap
  rwa [Submodule.map_top,LinearMap.range_eq_top.mpr i.symm.surjective] at h


omit [T2Space Y] in
theorem small_zero {F : SheafOfModules.{0} B.R} (hp : p ∈ U) (h : ZeroOn F U) : Small F p := by
  suffices (⊤ : Submodule (K B) (G F p)) = ⊥ by rw [AtPoint.Small,this]; exact Submodule.fg_bot
  apply bot_unique
  intro x _
  obtain ⟨V,i,hv,t,rfl⟩ := repr x hp
  rw [h i t,AtPoint.at_zero]
  exact Submodule.zero_mem _

include b hM sm a bc hf in
theorem proper_top_quotient (l : List B.Global) {Z : Set Y}
    (hz : Z.Finite) (hs : ∀ y ∉ Z, ∃ z ∈ l, B.val z y ≠ 0)
    (hc : ∀ y ∈ Z, ∃ C : PairCover A f y, C.s.card ≤ q+1) :
    Coherent B.R (Cuts.modList (imageModule g q M) l) := by
  have he : ZeroOn (Cuts.modList (imageModule g q M) l) ⟨Zᶜ,hz.isClosed.isOpen_compl⟩ :=
    Cuts.support b _ hs
  apply coherent_isolated b _ (isolated_finite hz he)
  intro y
  by_cases hy : y ∈ Z
  · obtain ⟨L,hl⟩ := hc y hy
    exact top_small g L b hM sm a bc hf hl l hz hs
  · exact small_zero hy he

include b hM sm a bc hf in
theorem proper_top_jets {I : Type} [Fintype I] (s : I → B.Global)
    (hs : {y | ∀ i, B.val (s i) y = 0}.Finite)
    (hc : ∀ y, (∀ i, B.val (s i) y = 0) → ∃ C : PairCover A f y, C.s.card ≤ q+1)
    (k : ℕ) : Coherent B.R (Cuts.jet (imageModule g q M) s k) := by
  apply proper_top_quotient g b hM sm a bc hf _ hs _ hc
  intro y hy
  obtain ⟨i,hi⟩ := not_forall.mp hy
  let j (_ : Fin k) := i
  refine ⟨_,List.mem_map.mpr ⟨j,by simp,rfl⟩,?_⟩
  change B.ev (U := ⊤) ⟨y,trivial⟩ (List.ofFn (fun _ : Fin k => s i)).prod ≠ 0
  simp only [List.ofFn_const,List.prod_replicate,map_pow]
  exact pow_ne_zero _ hi

end Oka.Grauert
