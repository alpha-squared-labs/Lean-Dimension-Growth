/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicTangentCoordinates
public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldProjectivePlaneCubic
import all DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldProjectivePlaneCubic
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Comparison of the original plane-cubic point count with a Weierstrass
equation over the same finite field. Two exceptional affine lines cost at
most six points. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem tangentLine_card (F : Poly k 2) (deg : F.totalDegree=3) (irr : Irreducible (geometric F))
    (p : Vec k 2) (J : Vec k 2 ≃ₗ[k] Vec k 2) (L : Poly k 2) (line : L.totalDegree ≤ 1)
    (proper : ∃ z, eval z L ≠ 0) :
    {z : Vec k 2 | eval (J z+p) F=0 ∧ eval z L=0}.ncard ≤ 3 := by
  let G := affineTranslate (-p) (linearPullback J.symm.toLinearMap L)
  have ev (z : Vec k 2) : eval (J z+p) G=eval z L := by
    rw [show G=_ from rfl,affineTranslate_eval,eval_linearPullback,add_neg_cancel_right,
        LinearEquiv.coe_toLinearMap,J.symm_apply_apply]
  have small : G.totalDegree ≤ 1 := (affineTranslate_degree ..).le.trans ((linearPullback_totalDegree_le ..).trans line)
  obtain ⟨z,nz⟩ := proper
  have nonzero : G ≠ 0 := fun h ↦ nz ((ev z).symm.trans (by rw [h,map_zero]))
  let ι := algebraMap k (Alg k)
  let j (x : Vec k 2) := ι ∘ x
  have inj : Function.Injective j := fun _ _ eq ↦ funext fun i ↦ ι.injective (congrFun eq i)
  have dd (P : Poly k 2) : (geometric P).totalDegree=P.totalDegree := by
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have nG : geometric G ≠ 0 := fun eq ↦ nonzero (map_injective ι ι.injective (eq.trans (map_zero _).symm))
  have nd : ¬ geometric F ∣ geometric G := fun h ↦ by
    have le := totalDegree_le_of_dvd_of_isDomain h nG
    rw [dd,dd,deg] at le
    omega
  let Z := {x : Vec k 2 | eval x F=0 ∧ eval x G=0}
  let S := (Set.toFinite Z).toFinset
  have b := affinePlaneIntersection_card (geometric F) (geometric G) irr nd (S.image j) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hf,hg⟩ := (Set.Finite.mem_toFinset (Set.toFinite Z)).mp hx
    exact ⟨(map_eval ι x F).symm.trans (by rw [hf,map_zero]),(map_eval ι x G).symm.trans (by rw [hg,map_zero])⟩)
  rw [Finset.card_image_of_injective _ inj,dd,dd,deg] at b
  change ((Set.toFinite Z).toFinset.card ≤ _) at b
  rw [←Set.ncard_eq_toFinset_card Z (Set.toFinite Z)] at b
  exact (Set.ncard_le_ncard_of_injOn (s:={z : Vec k 2 | eval (J z+p) F=0 ∧ eval z L=0})
      (t:=Z) (fun z ↦ J z+p) (fun z hz ↦ ⟨hz.1,(ev z).trans hz.2⟩)
      (fun _ _ _ _ eq ↦ J.injective (add_right_cancel eq))).trans (b.trans (by omega))

/-- An affine curve with a rational smooth point embeds into an affine
Weierstrass model off at most six rational points. The construction does
not require a rational flex and includes fields of characteristic 2 or 3. -/
theorem finiteField_planeCubic_weierstrassComparison (F : Poly k 2) (deg : F.totalDegree=3)
    (irr : Irreducible (geometric F)) (large : 3 < Fintype.card k)
    (p : Vec k 2) (on : eval p F=0) (regular : ∃ i, eval p (pderiv i F) ≠ 0) :
    ∃ W : WeierstrassCurve k, {x : Vec k 2 | eval x F=0}.ncard ≤
      {x : Vec k 2 | W.toAffine.Equation (x 0) (x 1)}.ncard+6 := by
  obtain ⟨J,H,value⟩ := planeCubic_tangentCoordinates F deg p on regular
  let Z := {z : Vec k 2 | eval (J z+p) F=0}
  let T := {z : Vec k 2 | z ∈ Z ∧ z 1=0}
  have tbound : T.ncard ≤ 3 := by
    simpa only [T,Z,eval_X,Set.mem_ofPred_eq] using tangentLine_card F deg irr p J (X 1)
      (totalDegree_X .. |>.le) ⟨![0,1],by simp⟩
  have cubic : H.A ≠ 0 ∨ H.D ≠ 0 := by
    by_contra! linear
    let f (a : k) : Vec k 2 := ![a,0]
    have inside (a : k) : f a ∈ T := by
      refine ⟨?_,rfl⟩
      change eval (J (f a)+p) F=0
      rw [value]
      simp [f,linear.1,linear.2]
    have count := Set.ncard_le_ncard_of_injOn (s:=Set.univ) f (fun a _ ↦ inside a)
      (fun x _ y _ eq ↦ show x=y from congrFun eq 0)
    exact large.not_ge ((by simpa using count : Fintype.card k ≤ T.ncard).trans tbound)
  obtain ⟨W,s,t,f,forward,injection⟩ := H.weierstrassOpen cubic
  let L : Poly k 2 := C (1:k)+C s*X 0+C t*X 1
  let S := {z : Vec k 2 | z ∈ Z ∧ 1+s*z 0+t*z 1=0}
  have sBound : S.ncard ≤ 3 := by
    have small (c : k) (i : Fin 2) : (C c*X i).totalDegree ≤ 1 := (totalDegree_mul ..).trans (by simp)
    have dl : L.totalDegree ≤ 1 := (totalDegree_add ..).trans (max_le
      ((totalDegree_add ..).trans (max_le (by simp) (small ..))) (small ..))
    simpa only [S,Z,L,map_add,map_mul,eval_C,eval_X,Set.mem_ofPred_eq] using
      tangentLine_card F deg irr p J L dl ⟨0,by simp [L]⟩
  let O := {z : Vec k 2 | z ∈ Z ∧ z 1≠0 ∧ 1+s*z 0+t*z 1≠0}
  let a (z : Vec k 2) : Vec k 2 := ![z 0/z 1,(z 1)⁻¹]
  have maps (z : Vec k 2) (hz : z ∈ O) :
      H.onCurve (a z) ∧ a z 1+s*a z 0+t ≠ 0 := by
    have nonzero := hz.2.1
    have eq := (value z).symm.trans hz.1
    constructor
    · change ((z 1)⁻¹)^2+(H.A*(z 0/z 1)^2+H.B*(z 0/z 1)+H.C)*(z 1)⁻¹ =
        H.D*(z 0/z 1)^3+H.E*(z 0/z 1)^2+H.F*(z 0/z 1)+H.G
      field_simp
      linear_combination eq
    · change (z 1)⁻¹+s*(z 0/z 1)+t ≠ 0
      intro eq
      apply hz.2.2
      field_simp at eq
      linear_combination eq
  have inject : Set.InjOn a O := by
    intro z hz z' _ same
    have vy : (z 1)⁻¹=(z' 1)⁻¹ := congrFun same 1
    have y := inv_injective vy
    have x : z 0/z 1=z' 0/z' 1 := congrFun same 0
    rw [←y] at x
    have xe := (div_left_inj₀ hz.2.1).mp x
    exact funext fun i ↦ by fin_cases i <;> assumption
  have ob := Set.ncard_le_ncard_of_injOn (f ∘ a) (fun z hz ↦ forward (maps z hz))
    (injection.comp inject maps)
  have cover : Z ⊆ O ∪ (S ∪ T) := by
    intro z hz
    by_cases v : z 1=0
    · exact Or.inr (Or.inr ⟨hz,v⟩)
    by_cases exc : 1+s*z 0+t*z 1=0
    · exact Or.inr (Or.inl ⟨hz,exc⟩)
    exact Or.inl ⟨hz,v,exc⟩
  have total := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le ..)
  have exceptional := Set.ncard_union_le S T
  have original : {x : Vec k 2 | eval x F=0}.ncard ≤ Z.ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun x ↦ J.symm (x-p))
    · intro x hx
      simpa only [Z,Set.mem_ofPred_eq,J.apply_symm_apply,sub_add_cancel] using hx
    · intro x _ y _ eq
      exact sub_left_inj.mp (J.symm.injective eq)
  exact ⟨W,by omega⟩

/-- Hasse's upper and lower bound in integer form for affine solutions of
a Weierstrass equation. Adding the one point at infinity gives the usual
projective Frobenius trace. This counts solutions even for a singular model. -/
def weierstrassTraceBound : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (W : WeierstrassCurve k),
    ((Nat.card k:ℤ) - (Nat.card {p : k × k // W.toAffine.Equation p.1 p.2}:ℤ))^2 ≤ 4*(Nat.card k:ℤ)

theorem weierstrass_upper_of_trace (W : WeierstrassCurve k)
    (src : ((Nat.card k : ℤ) - Nat.card {p : k × k // W.toAffine.Equation p.1 p.2})^2 ≤ 4*(Nat.card k : ℤ)) :
    ({z : Vec k 2 | W.toAffine.Equation (z 0) (z 1)}.ncard:ℝ) ≤ residueSize k+2*Real.sqrt (residueSize k) := by
  let Z := {z : Vec k 2 | W.toAffine.Equation (z 0) (z 1)}
  let e : Z ≃ {p : k × k // W.toAffine.Equation p.1 p.2} :=
    ⟨fun z ↦ ⟨(z.val 0,z.val 1),z.property⟩,fun p ↦ ⟨![p.val.1,p.val.2],p.property⟩,
      fun z ↦ Subtype.ext (by ext i; fin_cases i <;> rfl),fun _ ↦ rfl⟩
  rw [←Nat.card_congr e,Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at src
  change (Z.ncard:ℝ) ≤ residueSize k+2*Real.sqrt (residueSize k)
  have sq : (residueSize k - (Z.ncard:ℝ))^2 ≤ 4*residueSize k := by
    dsimp only [residueSize]
    exact_mod_cast src
  have qp : 0 ≤ residueSize k := Nat.cast_nonneg _
  have bounds : |residueSize k-(Z.ncard:ℝ)| ≤ 2*Real.sqrt (residueSize k) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith only [sq,Real.sq_sqrt qp]
  linarith only [(abs_le.mp bounds).1]

/-- A pointwise one-sided estimate on the Weierstrass equations over one
field suffices for every geometrically integral plane cubic over that field. -/
theorem finiteField_planeCubic_pointBound (C : ℝ) (cp : 0 ≤ C) (qt : 3 < Fintype.card k)
    (upper : ∀ W : WeierstrassCurve k, ({z : Vec k 2 | W.toAffine.Equation (z 0) (z 1)}.ncard : ℝ) ≤
      residueSize k + C * Real.sqrt (residueSize k)) (F : Poly k 2) (deg : F.totalDegree=3)
    (irr : Irreducible (geometric F)) : let q : ℝ := Fintype.card k
      CardBound {x : Vec k 2 | eval x F=0} (q+(C+6)*q^(1/2:ℝ)) := by
  intro q
  let Z := {x : Vec k 2 | eval x F=0}
  have one : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by dsimp only [q]; exact_mod_cast (by omega : 1≤Fintype.card k))
  rw [←Real.sqrt_eq_rpow]
  refine ⟨Set.toFinite _,?_⟩
  change (Z.ncard:ℝ) ≤ q+(C+6)*Real.sqrt q
  rcases Z.eq_empty_or_nonempty with empty | ⟨p,on⟩
  · rw [empty,Set.ncard_empty,Nat.cast_zero]
    dsimp only [q]
    positivity
  by_cases regular : ∃ i, eval p (pderiv i F) ≠ 0
  · obtain ⟨W,cmp⟩ := finiteField_planeCubic_weierstrassComparison F deg irr qt p on regular
    have est := upper W
    change _ ≤ q+C*Real.sqrt q at est
    have points : (Z.ncard:ℝ) ≤ ({x : Vec k 2 | W.toAffine.Equation (x 0) (x 1)}.ncard:ℝ)+6 := by
      exact_mod_cast cmp
    linarith only [points,est,one]
  · push Not at regular
    let ι := algebraMap k (Alg k)
    have singular : ι ∘ p ∈ singularCone (geometric F) := by
      refine ⟨(map_eval ι p F).symm.trans (by rw [show eval p F=0 from on,map_zero]),fun i ↦ ?_⟩
      change eval (ι ∘ p) (pderiv i (MvPolynomial.map ι F))=0
      rw [pderiv_map,←map_eval,regular,map_zero]
    have points : (Z.ncard:ℝ) ≤ q+2 := by
      dsimp only [Z,q]
      exact_mod_cast finiteField_singularPlaneCubic_card F deg irr ⟨_,singular⟩
    linarith only [points,one,mul_nonneg cp (Real.sqrt_nonneg q)]

/-- A one-sided Weierstrass point bound above a fixed threshold suffices
for the plane cubic estimate. The comparison loses at most six points. -/
theorem finiteField_planeCubic_of_weierstrassUpper (C Q : ℝ) (cp : 0 ≤ C)
    (upper : ∀ (l : Type) [Field l] [Fintype l], Q ≤ Fintype.card l → ∀ W : WeierstrassCurve l,
      ({z : Vec l 2 | W.toAffine.Equation (z 0) (z 1)}.ncard : ℝ) ≤
        residueSize l + C * Real.sqrt (residueSize l)) : finiteFieldSmoothProjectivePlaneCubicCount := by
  refine ⟨C+6,max Q 4,by linarith,(by norm_num : (1:ℝ)≤4).trans (le_max_right ..),?_⟩
  intro k _ _ large F deg irr _ q
  have four := (le_max_right ..).trans large
  have qt : 3 < Fintype.card k := by exact_mod_cast (by linarith : (3:ℝ)<Fintype.card k)
  exact finiteField_planeCubic_pointBound C cp qt (upper k ((le_max_left ..).trans large)) F deg irr

/-- In particular the Hasse inequality on all Weierstrass models gives the
finite-field plane cubic input, with an absolute constant eight. -/
theorem finiteField_planeCubic_of_Weierstrass (hasse : weierstrassTraceBound) :
    finiteFieldSmoothProjectivePlaneCubicCount :=
  finiteField_planeCubic_of_weierstrassUpper 2 1 (by norm_num)
    (fun k _ _ _ W ↦ weierstrass_upper_of_trace W (hasse k W))

end DimensionGrowth
