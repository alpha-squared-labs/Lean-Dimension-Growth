/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianNormShell
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitTransverseChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil

/-! Singular output of the two-endpoint pencil with conjugate binary
factors. A rational point forces both binary factors onto the
displacement line. Its scalar and both endpoint deletions are recovered
by a single field element and one ground-field scale. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def segreHermitianValue (k : Type) [Field k] [Fintype k] {E : Type} [Field E] [Algebra k E] (x : Vec E 2) : Vec E 4 :=
  binarySegre x (hermitianConj k E ∘ x)

omit [Fintype E] in
private theorem hermitianValue_zero (x : Vec E 2) : segreHermitianValue k x=0 ↔ x=0 := by
  constructor
  · intro eq
    funext i;fin_cases i
    · have h : x 0*hermitianConj k E (x 0)=0 := congrFun eq 0
      exact (mul_eq_zero.mp h).elim id ((map_eq_zero _).mp)
    · have h : x 1*hermitianConj k E (x 1)=0 := congrFun eq 3
      exact (mul_eq_zero.mp h).elim id ((map_eq_zero _).mp)
  · rintro rfl;funext i;fin_cases i <;> simp [segreHermitianValue,binarySegre]

theorem segreHermitianValue_scale (deg : finrank k E=2) (u : E) (x : Vec E 2) :
    segreHermitianValue k (u • x)=algebraMap k E (Algebra.norm k u) • segreHermitianValue k x := by
  rw [hermitianConj_norm deg]
  funext i;fin_cases i <;> simp [segreHermitianValue,binarySegre] <;> ring

def segreHermitianPairOpen (p : Vec E 2) (W : Vec E 4) (z : k × k × Vec E 2) : Prop :=
  z.1*z.2.1*(z.1+z.2.1)≠0 ∧ z.2.2≠0 ∧ z.2.2+p≠0 ∧
    algebraMap k E z.1 • segreHermitianValue k z.2.2+algebraMap k E z.2.1 • segreHermitianValue k (z.2.2+p)=W

private theorem hermitianPencil_det (x p : Vec E 2) (b r : k) :
    segreOutputDet (algebraMap k E b • segreHermitianValue k x+algebraMap k E r • segreHermitianValue k (x+p))=
      algebraMap k E b*algebraMap k E r*segreRulingDet p x*hermitianConj k E (segreRulingDet p x) := by
  have identity (B R : E) (σ : E →+* E) : segreOutputDet (B • binarySegre x (σ ∘ x)+R • binarySegre (x+p) (σ ∘ (x+p)))=
      B*R*segreRulingDet p x*σ (segreRulingDet p x) := by
    simp [segreOutputDet,binarySegre,segreRulingDet];ring
  exact identity _ _ _

/-- For singular Hermitian output the actual point is a multiple of the
displacement. The proportionality multiplier on the output lies in k. -/
theorem segreHermitian_singularEndpoint (deg : finrank k E=2) (p : Vec E 2) (np : p≠0) (W : Vec E 4)
    (det : segreOutputDet W=0) (z : k × k × Vec E 2) (hit : segreHermitianPairOpen p W z) :
    ∃ u : E,z.2.2=u • p ∧ W=algebraMap k E (z.1*Algebra.norm k u+z.2.1*Algebra.norm k (u+1)) • segreHermitianValue k p := by
  obtain ⟨b,r,x⟩ := z
  obtain ⟨unit,_,_,eq⟩ := hit
  have nb := left_ne_zero_of_mul (left_ne_zero_of_mul unit)
  have nr := right_ne_zero_of_mul (left_ne_zero_of_mul unit)
  have product := (hermitianPencil_det x p b r).symm.trans ((congrArg segreOutputDet eq).trans det)
  have drop : segreRulingDet p x=0 := by
    by_contra h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero_iff _ (algebraMap k E).injective).mpr nb)
      ((map_ne_zero_iff _ (algebraMap k E).injective).mpr nr)) h) ((map_ne_zero_iff _ (hermitianConj k E).injective).mpr h) product
  obtain ⟨u,px⟩ := binary_multiple np drop
  refine ⟨u,px,?_⟩
  change algebraMap k E b • segreHermitianValue k x+algebraMap k E r • segreHermitianValue k (x+p)=W at eq
  rw [←eq,px,show u • p+p=(u+1) • p from by rw [add_smul,one_smul],
    segreHermitianValue_scale deg,segreHermitianValue_scale deg]
  simp only [map_add,map_mul,add_smul,smul_smul]

def segreHermitianAlignedOpen (a : k) (z : E × k) : Prop :=
  z.1≠0 ∧ z.1+1≠0 ∧ z.2≠0 ∧ a-z.2≠0 ∧
    a*Algebra.norm k (z.1+1)-z.2*(Algebra.norm k (z.1+1)-Algebra.norm k z.1)≠0

def segreHermitianAlignedPoint (p : Vec E 2) (a : k) (z : E × k) : k × k × Vec E 2 :=
  ((a-z.2)/Algebra.norm k z.1,z.2/Algebra.norm k (z.1+1),z.1 • p)

omit [Fintype k] in
private theorem normScale_add (a s m n : k) (nm : m≠0) (nn : n≠0) :
    (a-s)/m+s/n=(a*n-s*(n-m))/(m*n) := by field_simp;ring

/-- An exact, injective parametrization of the masked proportional
Hermitian fibre, including a = 0. -/
theorem segreHermitian_proportionalFibre (deg : finrank k E=2) (p : Vec E 2) (np : p≠0) (a : k) :
    Set.BijOn (segreHermitianAlignedPoint p a) {z | segreHermitianAlignedOpen a z}
      {z | segreHermitianPairOpen p (algebraMap k E a • segreHermitianValue k p) z} := by
  let W := algebraMap k E a • segreHermitianValue k p
  have npv : segreHermitianValue k p≠0 := fun eq ↦ np ((hermitianValue_zero p).mp eq)
  have shift (u : E) : u • p+p=(u+1) • p := by rw [add_smul,one_smul]
  have pure (b : E) (x y : Vec E 2) : segreOutputDet (b • binarySegre x y)=0 := by simp [segreOutputDet,binarySegre];ring
  have det : segreOutputDet W=0 := pure _ _ _
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,s⟩ ⟨nu,pu,ns,nas,off⟩
    have nm := (Algebra.norm_ne_zero_iff (R:=k)).mpr nu
    have nn := (Algebra.norm_ne_zero_iff (R:=k)).mpr pu
    have both := (normScale_add a s _ _ nm nn).trans_ne (div_ne_zero off (mul_ne_zero nm nn))
    refine ⟨mul_ne_zero (mul_ne_zero (div_ne_zero nas nm) (div_ne_zero ns nn)) both,smul_ne_zero nu np,?_,?_⟩
    · change u • p+p≠0
      rw [shift];exact smul_ne_zero pu np
    · change algebraMap k E ((a-s)/Algebra.norm k u) • segreHermitianValue k (u • p)+
        algebraMap k E (s/Algebra.norm k (u+1)) • segreHermitianValue k (u • p+p)=_
      rw [shift,segreHermitianValue_scale deg,segreHermitianValue_scale deg,smul_smul,smul_smul,←add_smul,←map_mul,←map_mul,←map_add,
        div_mul_cancel₀ _ nm,div_mul_cancel₀ _ nn,sub_add_cancel]
  · rintro ⟨u,s⟩ _ ⟨v,t⟩ hv eq
    have point : u • p=v • p := congrArg (fun z : k × k × Vec E 2 ↦ z.2.2) eq
    obtain rfl := smul_left_injective E np point
    have nn := (Algebra.norm_ne_zero_iff (R:=k)).mpr hv.2.1
    have scalar : s/Algebra.norm k (u+1)=t/Algebra.norm k (u+1) := congrArg (fun z : k × k × Vec E 2 ↦ z.2.1) eq
    exact Prod.ext rfl ((div_left_inj₀ nn).mp scalar)
  · rintro ⟨b,r,x⟩ hit
    obtain ⟨u,px,out⟩ := segreHermitian_singularEndpoint deg p np W det (b,r,x) hit
    obtain ⟨unit,first,last,_⟩ := hit
    change x=u • p at px
    have nu : u≠0 := fun z ↦ first (by change x=0;rw [px,z,zero_smul])
    have pu : u+1≠0 := fun z ↦ last (by change x+p=0;rw [px,shift,z,zero_smul])
    have nm := (Algebra.norm_ne_zero_iff (R:=k)).mpr nu
    have nn := (Algebra.norm_ne_zero_iff (R:=k)).mpr pu
    let s := r*Algebra.norm k (u+1)
    have eq : a=b*Algebra.norm k u+r*Algebra.norm k (u+1) := (algebraMap k E).injective (smul_left_injective E npv out)
    have diff : a-s=b*Algebra.norm k u := by dsimp only [s];rw [eq,add_sub_cancel_right]
    have bEq : (a-s)/Algebra.norm k u=b := (div_eq_iff nm).mpr diff
    have rEq : s/Algebra.norm k (u+1)=r := mul_div_cancel_right₀ _ nn
    have off : a*Algebra.norm k (u+1)-s*(Algebra.norm k (u+1)-Algebra.norm k u)≠0 := by
      intro van
      have bad := normScale_add a s _ _ nm nn
      rw [van,zero_div,bEq,rEq] at bad
      exact right_ne_zero_of_mul unit bad
    exact ⟨(u,s),⟨nu,pu,mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul unit)) nn,
      diff.trans_ne (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul unit)) nm),off⟩,Prod.ext bEq (Prod.ext rEq px.symm)⟩

end DimensionGrowth
