module

public import Oka.AmbientJetOperators

/-! The zeroth jet is a ring homomorphism. Each normal coefficient satisfies the Leibniz rule in the actual reduced local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AmbientJet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm AnalyticChart RegularSequence
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {y : Y}
variable {Z : Set V} {u : Y → V} {v : V → Y} {I : Type} [Fintype I]

variable (m : Param B Z u v y)
variable {F G : V × (I → ℂ) → ℂ} {p : V × (I → ℂ)}

theorem germ_const (p : V) (z : ℂ) : germAt p (fun _ => z) = scalar (atlas V) (pt p) z :=
  value_eq (rep_const (atlas V) z)

theorem germ_add (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) :
    germAt p (F + G) = germAt p F + germAt p G :=
  value_eq ((represents_germ h).add (represents_germ k))

theorem germ_mul (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) :
    germAt p (F * G) = germAt p F * germAt p G :=
  value_eq ((represents_germ h).mul (represents_germ k))

def restriction (I : Type) [Fintype I] : base (origin I (u y)) →+* baseStalk B y where
  toFun := applyOp m along
  map_zero' := by
    rw [← show germAt (origin I (u y)) (fun _ => 0) = 0 by rw [germ_const,map_zero]]
    exact (along_rep m analyticAt_const).unique rep_zero
  map_one' := by
    rw [← show germAt (origin I (u y)) (fun _ => 1) = 1 by rw [germ_const,map_one]]
    exact (along_rep m analyticAt_const).unique rep_one
  map_add' a b := by
    obtain ⟨f,h,rfl⟩ := has_rep a
    obtain ⟨g,k,rfl⟩ := has_rep b
    rw [← germ_add h k]
    exact (along_rep m (h.add k)).unique ((along_rep m h).add (along_rep m k))
  map_mul' a b := by
    obtain ⟨f,h,rfl⟩ := has_rep a
    obtain ⟨g,k,rfl⟩ := has_rep b
    rw [← germ_mul h k]
    exact (along_rep m (h.mul k)).unique ((along_rep m h).mul (along_rep m k))

theorem partial_constant (w : ℂ) (i : I) :
    applyOp m (partialAlong i) (germAt (origin I (u y)) (fun _ => w)) = 0 := by
  apply (partial_rep m analyticAt_const i).unique
  convert (rep_zero (A := B) (x := y)) using 1
  funext t
  simp [partialAlong]

def normal (i : I) : base (origin I (u y)) →+ baseStalk B y where
  toFun := applyOp m (partialAlong i)
  map_zero' := by
    simpa only [germ_const,map_zero] using partial_constant m 0 i
  map_add' a b := by
    obtain ⟨f,h,rfl⟩ := has_rep a
    obtain ⟨g,k,rfl⟩ := has_rep b
    rw [← germ_add h k]
    apply (partial_rep m (h.add k) i).unique
    apply ((partial_rep m h i).add (partial_rep m k i)).congr
    have c := ((ContinuousLinearMap.inl ℂ V (I → ℂ)).continuous.tendsto (u y)).comp m.cont
    filter_upwards [c.eventually h.eventually_analyticAt,c.eventually k.eventually_analyticAt]
      with z hf hg
    simp only [Pi.add_apply,Function.comp_apply,partialAlong]
    rw [fderiv_add (x := origin I (u z)) hf.differentiableAt hg.differentiableAt]
    rfl

theorem leibniz (i : I) (a b : base (origin I (u y))) :
    normal m i (a * b) =
      restriction m I a * normal m i b + restriction m I b * normal m i a := by
  obtain ⟨f,h,rfl⟩ := has_rep a
  obtain ⟨g,k,rfl⟩ := has_rep b
  rw [← germ_mul h k]
  apply (partial_rep m (h.mul k) i).unique
  apply (((along_rep m h).mul (partial_rep m k i)).add
    ((along_rep m k).mul (partial_rep m h i))).congr
  have c := ((ContinuousLinearMap.inl ℂ V (I → ℂ)).continuous.tendsto (u y)).comp m.cont
  filter_upwards [c.eventually h.eventually_analyticAt,c.eventually k.eventually_analyticAt]
    with z hf hg
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,partialAlong,along]
  rw [fderiv_mul (x := origin I (u z)) hf.differentiableAt hg.differentiableAt]
  rfl
end Oka.Grauert.AmbientJet
