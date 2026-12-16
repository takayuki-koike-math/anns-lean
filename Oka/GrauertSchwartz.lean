module

public import Oka.GrauertCycles
public import Oka.GrauertPerturbation

/-! From a small-tail factorization of the restriction to finite simultaneous
frames on both complexes. The finite columns are chosen on one neighbourhood
and work over every test open in it. -/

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



/-- Local finite approximation on the *smaller* cover. The infinite part
is controlled in a complete auxiliary space, before dividing by boundaries. -/
def Approx (good : Opens Y → Prop) (h : r ≫ d' = d ≫ t) (h' : b' ≫ d' = 0)
    (P : Columns D U J) (i : V ≤ U) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (g : I → Z d' (P.image t) i),
    ∀ {W : Opens Y} (k : W ≤ V), good W →
      ∃ F : Perturbation (Coeff R W)
        (bdry h' (P.image t) (k.trans i)).toAddMonoidHom (fun l => zcut k (g l)),
        ∀ x, ∃ z, F.π z = shrink h P (k.trans i) x

def pack (x : I → Z d P i) [Fintype I] : Columns B V P.I where
  I := I
  finite := inferInstance
  s l := (x l).val.1
  m l := (x l).val.2

theorem frame_of_decomp [Fintype I] (h₀ : b ≫ d = 0)
    {good : Opens Y → Prop} (x : I → Z d P i)
    (span : ∀ {W : Opens Y} (k : W ≤ V), good W → ∀ z : Z d P (k.trans i),
      ∃ y a, z = bdry h₀ P (k.trans i) y + zsum x k a) :
    Frames good b d P i (pack x) := by
  refine ⟨fun l => (x l).property,?_⟩
  intro W k hw w a ha
  obtain ⟨y,c,he⟩ := span k hw ⟨(w,a),ha⟩
  have h := congrArg Subtype.val he
  rw [Submodule.coe_add,zsum_val] at h
  refine ⟨c,y,congrArg Prod.fst h,?_⟩
  exact (congrArg Prod.snd h).trans (zero_add _)

theorem zcut_bdry (h₀ : b ≫ d = 0) (y : Sec A V) (k : W ≤ V) :
    zcut k (bdry h₀ P i y) = bdry h₀ P (k.trans i) (rst A k y) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (action_res b k y).symm
  · funext l
    exact map_zero (ρ R k)

theorem zcut_add (k : W ≤ V) (x y : Z d P i) :
    zcut k (x+y) = zcut k x + zcut k y :=
  Subtype.ext (Prod.ext (map_add _ _ _) (funext fun _ => map_add (ρ R k) _ _))

theorem zcut_shrink (h : r ≫ d' = d ≫ t) (k : W ≤ V) (x : Z d P i) :
    zcut k (shrink h P i x) = shrink h P (k.trans i) (zcut k x) :=
  Subtype.ext (Prod.ext (action_res r k _).symm rfl)

theorem shrink_sum (h : r ≫ d' = d ≫ t) [Fintype I] (x : I → Z d P i)
    (k : W ≤ V) (a : Row R I W) :
    shrink h P (k.trans i) (zsum x k a) =
      zsum (fun l => shrink h P i (x l)) k a := by
  simp only [zsum,map_sum,map_smul,zcut_shrink]

theorem zsum_split (h' : b' ≫ d' = 0) [Fintype I] (P : Columns D' U J)
    (g x : I → Z d' P i) (y : I → Sec A' V)
    (he : ∀ l, g l = bdry h' P i (y l) + x l) (k : W ≤ V) (a : Row R I W) :
    zsum g k a = bdry h' P (k.trans i) (lin y k a) + zsum x k a := by
  simp only [zsum,he,zcut_add,zcut_bdry,smul_add,Finset.sum_add_distrib,lin,map_sum,map_smul]

variable {δ : D ⟶ E}

/-- A single step of the descending finiteness argument. -/
theorem schwartz {good : Opens Y → Prop} (h : r ≫ d' = d ≫ t)
    (h₀ : b ≫ d = 0) (h' : b' ≫ d' = 0) (hc : Compatible δ P) (hv : good V)
    (compare : ∀ {W : Opens Y}, W ≤ V → good W →
      Hit b' d d' r W ∧ Detect b d b' r W ∧ Detect d δ d' t W)
    (ha : Approx good h h' P i) :
    ∃ Q : Columns B V P.I, Frames good b d P i Q ∧
      Frames good b' d' (P.image t) i (Q.image r) := by
  obtain ⟨I,fI,g,hg⟩ := ha
  obtain ⟨h₁,_,h₂⟩ := compare le_rfl hv
  choose y x he using fun l => cone_hit h hc h₁ h₂ h' (g l)
  let u := fun l => shrink h P i (x l)
  have span {W : Opens Y} (k : W ≤ V) (hw : good W) (z : Z d P (k.trans i)) :
      ∃ w a, shrink h P (k.trans i) z = bdry h' (P.image t) (k.trans i) w + zsum u k a := by
    obtain ⟨F,hF⟩ := hg k hw
    obtain ⟨w,a,hw⟩ := perturb F _ (hF z)
    change shrink h P (k.trans i) z =
        bdry h' (P.image t) (k.trans i) w + zsum g k a at hw
    exact ⟨w + lin y k a,a,by rw [hw,zsum_split h' _ _ u y he,map_add,add_assoc]⟩
  refine ⟨pack x,frame_of_decomp h₀ x ?_,frame_of_decomp h' u ?_⟩
  · intro W k hw z
    obtain ⟨w,a,he⟩ := span k hw z
    have e : shrink h P (k.trans i) (z - zsum x k a) = bdry h' (P.image t) (k.trans i) w := by
      rw [map_sub,shrink_sum,he]
      exact add_sub_cancel_right _ _
    obtain ⟨w',hw'⟩ := cone_detect h (compare k hw).2.1 h₀ h' _ _ e
    exact ⟨w',a,sub_eq_iff_eq_add.mp hw'⟩
  · intro W k hw z
    obtain ⟨h₁,_,h₂⟩ := compare k hw
    obtain ⟨w,l,hl⟩ := cone_hit h hc h₁ h₂ h' z
    obtain ⟨w',a,he⟩ := span k hw l
    exact ⟨w+w',a,by rw [hl,he,map_add,add_assoc]⟩

end Oka.Grauert
