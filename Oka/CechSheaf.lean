module

public import Oka.CechLeray
public import Oka.GrauertDescent

/-! The relative ordered Čech complex as actual sheaves of modules over the base.
The ring action uses the morphism of ringed spaces on every intersection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)


section
variable (M : SheafOfModules.{0} R) (Ω : I → Opens X) (l : List I) (n : ℕ)

def object (D : Opens Y) : ModuleCat (Coeff S D) :=
  letI : ∀ t : Pick l n, Module (Coeff S D) (Sec M (area Ω (pre f D) t)) :=
    fun t => Module.compHom _ ((ρ R (area_le (Ω := Ω) t)).comp (pull σ D))
  ModuleCat.of (Coeff S D) (Co M Ω (pre f D) l n)

def presheaf : PresheafOfModules S.obj where
  obj D := object σ M Ω l n D.unop
  map {D P} i := ModuleCat.ofHom (X := object σ M Ω l n D.unop)
    (Y := (ModuleCat.restrictScalars (S.obj.map i).hom).obj (object σ M Ω l n P.unop))
    { toFun := res le_rfl (pre_le f i.unop.le)
      map_add' := res_add _ _
      map_smul' := by
        intro a x
        change res le_rfl (pre_le f i.unop.le) (mul (pull σ D.unop a) x) =
          mul (pull σ P.unop (ρ S i.unop.le a)) (res _ _ x)
        rw [res_mul,pull_res] }
  map_id _ := by ext x; exact res_id x
  map_comp i j := by
    ext x
    exact (res_res le_rfl le_rfl (pre_le f j.unop.le) (pre_le f i.unop.le) x).symm

theorem gluing {J : Type} (V : J → Opens Y)
    (s : ∀ j, Co M Ω (pre f (V j)) l n)
    (h : ∀ i j, res le_rfl (pre_le f (inf_le_left (b := V j))) (s i) =
      res le_rfl (pre_le f inf_le_right) (s j)) :
    ∃! x : Co M Ω (pre f (iSup V)) l n, ∀ i, res le_rfl (pre_le f (le_iSup V i)) x = s i := by
  let A (i : J) (t : Pick l n) := area Ω (pre f (V i)) t
  have hi (t : Pick l n) (i : J) : A i t ≤ area Ω (pre f (iSup V)) t :=
    mono le_rfl (pre_le f (le_iSup V i)) t
  have hc (t : Pick l n) : ∀ x ∈ area Ω (pre f (iSup V)) t, ∃ i, x ∈ A i t := by
    intro x hx
    rw [area_eq] at hx
    obtain ⟨i,he⟩ := Opens.mem_iSup.mp (show f x ∈ iSup V from hx.1)
    exact ⟨i,by unfold A; rw [area_eq]; exact ⟨he,hx.2⟩⟩
  have eq (t : Pick l n) (i j : J) (U : Opens X) (a : U ≤ A i t) (b : U ≤ A j t) :
      rst M a (s i t) = rst M b (s j t) := by
    have e : U ≤ area Ω (pre f (V i ⊓ V j)) t := by
      unfold A at a b
      rw [area_eq] at a b ⊢
      exact fun _ hx => ⟨⟨(a hx).1,(b hx).1⟩,(a hx).2⟩
    have he := congrArg (rst M e) (congrFun (h i j) t)
    unfold res at he
    rwa [rst_rst,rst_rst] at he
  choose x hx using fun t => Cartan.rr_glue (under M) (fun i => A i t) (hi t) (hc t)
    (fun i => s i t) (eq t)
  refine ⟨x,fun i => funext fun t => hx t i,?_⟩
  intro y hy
  funext t
  exact local_eq M (hi t) (hc t) _ _ (fun i => (congrFun (hy i) t).trans (hx t i).symm)

def sheaf : SheafOfModules S where
  val := presheaf σ M Ω l n
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro J V s h
    exact gluing M Ω l n V s h

def differential : sheaf σ M Ω l n ⟶ sheaf σ M Ω l (n+1) where
  val := {
    app := fun V => ModuleCat.ofHom (X := object σ M Ω l n V.unop)
      (Y := object σ M Ω l (n+1) V.unop)
      { toFun := δ
        map_add' := δ_add
        map_smul' := fun a x => δ_mul (pull σ _ a) x }
    naturality := by
      intro V W i
      ext x
      exact δ_res le_rfl (pre_le f i.unop.le) x }

def tower : Tower S where
  X n := sheaf σ M Ω l n
  d n := if n = 0 then 0 else differential σ M Ω l n
  start := by simp
  sq := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero,ite_false]
      ext V x
      exact δδ x

end

def narrow (h : Λ ≤ Ω) (M : SheafOfModules.{0} R) (l : List I) (n : ℕ) :
    sheaf σ M Ω l n ⟶ sheaf σ M Λ l n where
  val := {
    app := fun V => ModuleCat.ofHom (X := object σ M Ω l n V.unop)
      (Y := object σ M Λ l n V.unop)
      { toFun := res h le_rfl
        map_add' := res_add h le_rfl
        map_smul' := by
          intro a x
          have eq := res_mul h le_rfl (pull σ V.unop a) x
          rw [ρ_id] at eq
          exact eq }
    naturality := by
      intro V W i
      ext x
      exact (res_res h le_rfl le_rfl (pre_le f i.unop.le) x).trans
        (res_res le_rfl h (pre_le f i.unop.le) le_rfl x).symm }

def shrinkCover (h : Λ ≤ Ω) (M : SheafOfModules.{0} R) (l : List I) :
    Restriction (tower σ M Ω l) (tower σ M Λ l) where
  r n := if n = 0 then 0 else narrow σ h M l n
  comm := by
    intro n
    cases n with
    | zero => simp [tower]
    | succ n =>
      simp only [tower,Nat.succ_ne_zero,ite_false]
      ext V x
      exact δ_res h le_rfl x

end Oka.Grauert.Cech
