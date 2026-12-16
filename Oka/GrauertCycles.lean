module

public import Oka.GrauertStep

/-! Cycles of the cone of the partial finite complex, with the zero previous
free term. Only two consecutive cohomology comparisons are needed. -/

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
variable {A B D : SheafOfModules.{0} R}
variable {b : A ⟶ B} {d : B ⟶ D}
variable {E : SheafOfModules.{0} R} {e : E ⟶ A}
variable {A' B' D' : SheafOfModules.{0} R} {b' : A' ⟶ B'} {d' : B' ⟶ D'}
variable {r : B ⟶ B'} {t : D ⟶ D'} {P : Columns D U J} {i : V ≤ U}



theorem lin_add [Fintype I] (g : I → Sec M U) (i : V ≤ U) (a b : Row R I V) :
    lin g i (a+b) = lin g i a + lin g i b := by
  simp only [lin,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem lin_smul [Fintype I] (g : I → Sec M U) (i : V ≤ U) (a : Row R I V) (z : Coeff R V) :
    lin g i (z • a) = z • lin g i a := by
  simp only [lin,Pi.smul_apply,smul_assoc,Finset.smul_sum]

def cycles (d : B ⟶ D) (P : Columns D U J) (i : V ≤ U) :
    Submodule (Coeff R V) (Sec B V × Row R P.I V) where
  carrier := {x | Closed d P i x.1 x.2}
  zero_mem' := ⟨by change action d V 0 = lin _ i 0; simp [lin],mix_zero _ _⟩
  add_mem' := by
    rintro ⟨x,a⟩ ⟨y,c⟩ ⟨hx,ha⟩ ⟨hy,hc⟩
    change Closed _ _ _ (x+y) (a+c)
    change action d V x = lin P.s i a at hx
    change action d V y = lin P.s i c at hy
    constructor
    · rw [map_add,hx,hy,lin_add]
    · suffices mix P.m i (a+c) = mix P.m i a + mix P.m i c by rw [this,ha,hc,add_zero]
      funext l
      simp [mix,add_mul,Finset.sum_add_distrib]
  smul_mem' := by
    rintro z ⟨x,a⟩ ⟨hx,ha⟩
    change Closed _ _ _ (z • x) (z • a)
    change action d V x = lin P.s i a at hx
    constructor
    · rw [map_smul,hx,lin_smul]
    · suffices mix P.m i (z • a) = z • mix P.m i a by rw [this,ha,smul_zero]
      funext l
      simp [mix,mul_assoc,Finset.mul_sum]

abbrev Z (d : B ⟶ D) (P : Columns D U J) (i : V ≤ U) := ↥(cycles d P i)

def Columns.image (P : Columns D U J) (t : D ⟶ D') : Columns D' U J where
  I := P.I
  finite := P.finite
  s l := action t U (P.s l)
  m := P.m

def shrink (h : r ≫ d' = d ≫ t) (P : Columns D U J) (i : V ≤ U) :
    Z d P i →ₗ[Coeff R V] Z d' (P.image t) i where
  toFun x := ⟨(action r V x.val.1,x.val.2),by
    have hx : Closed d P i x.val.1 x.val.2 := x.property
    refine ⟨?_,hx.2⟩
    change action d' V (action r V _) = lin (fun l => action t U (P.s l)) i _
    rw [action_comp,h,← action_comp,hx.1,lin_act]⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add (action r V) _ _) rfl)
  map_smul' z x := Subtype.ext (Prod.ext (map_smul (action r V) _ _) rfl)

def bdry (h : b ≫ d = 0) (P : Columns D U J) (i : V ≤ U) :
    Sec A V →ₗ[Coeff R V] Z d P i where
  toFun y := ⟨(action b V y,0),by
    refine ⟨?_,mix_zero _ _⟩
    change action d V (action b V _) = lin P.s i 0
    rw [action_null h]
    simp [lin]⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add (action b V) _ _) (add_zero _).symm)
  map_smul' z x := Subtype.ext (Prod.ext (map_smul (action b V) _ _) (smul_zero _).symm)

def zcut (k : W ≤ V) (x : Z d P i) : Z d P (k.trans i) :=
  ⟨(rst B k x.val.1,cut k x.val.2),closed_cut (show Closed d P i _ _ from x.property) k⟩

def zsum [Fintype I] (x : I → Z d P i) (k : W ≤ V) (a : Row R I W) : Z d P (k.trans i) :=
  ∑ l, a l • zcut k (x l)

theorem zsum_val [Fintype I] (x : I → Z d P i) (k : W ≤ V) (a : Row R I W) :
    (zsum x k a).val =
    (lin (fun l => (x l).val.1) k a,mix (fun l => (x l).val.2) k a) := by
  unfold zsum
  rw [Submodule.coe_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    funext l
    rw [Finset.sum_apply]
    rfl

/-- The equation in the previous degree makes the linear combination of
its generators a cycle whenever the corresponding row vanishes. -/
def Compatible (e : D ⟶ E) (P : Columns D U J) : Prop :=
  ∀ {V : Opens Y} (i : V ≤ U) (a : Row R P.I V), mix P.m i a = 0 →
    action e V (lin P.s i a) = 0

/-- Sectionwise injectivity on cohomology, recorded as detection of boundaries. -/
def Detect (b : A ⟶ B) (d : B ⟶ D) (b' : A' ⟶ B') (r : B ⟶ B') (V : Opens Y) : Prop :=
  ∀ x, action d V x = 0 → ∀ y, action b' V y = action r V x → ∃ z, action b V z = x

/-- Sectionwise surjectivity on cohomology. -/
def Hit (b' : A' ⟶ B') (d : B ⟶ D) (d' : B' ⟶ D') (r : B ⟶ B') (V : Opens Y) : Prop :=
  ∀ x, action d' V x = 0 → ∃ y z, action d V z = 0 ∧ x = action b' V y + action r V z

variable {δ : D ⟶ E}

theorem cone_hit (h : r ≫ d' = d ≫ t) (hc : Compatible δ P)
    (h₁ : Hit b' d d' r V) (h₂ : Detect d δ d' t V) (h' : b' ≫ d' = 0)
    (x : Z d' (P.image t) i) :
    ∃ y z, x = bdry h' (P.image t) i y + shrink h P i z := by
  let a : Row R P.I V := x.val.2
  have hx : Closed d' (P.image t) i x.val.1 a := x.property
  have he : action d' V x.val.1 = action t V (lin P.s i a) := by
    rw [hx.1,lin_act]
    rfl
  obtain ⟨w,hw⟩ := h₂ _ (hc i a hx.2) _ he
  have hz : action d' V (x.val.1 - action r V w) = 0 := by
    rw [map_sub,he,action_comp,h,← action_comp,hw,sub_self]
  obtain ⟨y,z,hz,hy⟩ := h₁ _ hz
  refine ⟨y,⟨(z+w,a),?_⟩,Subtype.ext ?_⟩
  · change Closed d P i (z+w) a
    exact ⟨by rw [map_add,hz,zero_add,hw],hx.2⟩
  · apply Prod.ext
    · change x.val.1 = action b' V y + action r V (z+w)
      rw [map_add,← add_assoc,← hy,sub_add_cancel]
    · exact (zero_add a).symm

theorem cone_detect (h : r ≫ d' = d ≫ t) (h₁ : Detect b d b' r V)
    (h₀ : b ≫ d = 0) (h' : b' ≫ d' = 0) (x : Z d P i) (y : Sec A' V)
    (he : shrink h P i x = bdry h' (P.image t) i y) :
    ∃ z, x = bdry h₀ P i z := by
  have ha : x.val.2 = 0 := congrArg (fun q => q.val.2) he
  have hc : Closed d P i x.val.1 x.val.2 := x.property
  have hx : action d V x.val.1 = 0 := by rw [hc.1,ha]; simp [lin]
  obtain ⟨z,hz⟩ := h₁ _ hx y (congrArg (fun q => q.val.1) he.symm)
  exact ⟨z,Subtype.ext (Prod.ext hz.symm ha)⟩

end Oka.Grauert
