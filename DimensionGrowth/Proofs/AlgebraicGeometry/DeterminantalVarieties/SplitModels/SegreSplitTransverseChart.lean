/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitPairCoordinates
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters

/-! Distinct binary lines on both sides of the centered Segre pencil.
Its determinant fixes the nonzero scalar a independently of the chosen
point on the fibre. The residual domain has just two parameters. -/

@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

omit [Field k] in
private theorem pair_point_xy (w : Vec k 4) : ∃ x y : Vec k 2,w=segreAxisBlocks false x y :=
  ⟨![w 0,w 1],![w 2,w 3],funext fun i ↦ by fin_cases i <;> rfl⟩

private theorem det_scaled_pure (c : k) (x y : Vec k 2) : segreOutputDet (c • binarySegre x y)=0 := by
  simp [segreOutputDet,binarySegre];ring

private theorem det_transverse (c : k) (P Y X V : Vec k 2) :
    segreOutputDet (c • binarySegre P Y+binarySegre X V)=c*segreRulingDet X P*segreRulingDet V Y := by
  simp [segreOutputDet,segreRulingDet,binarySegre];ring

private theorem centre_complete (b r : k) (unit : b+r≠0) (A B P Y : Vec k 2) :
    (b+r) • binarySegre (A+(r/(b+r)) • P) (B+(r/(b+r)) • Y)+(b*r/(b+r)) • binarySegre P Y=
      b • binarySegre A B+r • binarySegre (A+P) (B+Y) := by
  funext i;fin_cases i <;> simp [binarySegre] <;> field_simp [unit] <;> ring

/-- Completing the two tensor endpoints produces a nonzero scalar and
a rational pure tensor on the same matrix pencil. -/
theorem segreSplit_pencil_of_point (P Y : Vec k 2) (W : Vec k 4) (w : k × k × Vec k 4)
    (hit : segrePairOpen (segreAxisBlocks false P Y) W w) :
    ∃ (a : k) (X V : Vec k 2), a≠0 ∧ W=a • binarySegre P Y+binarySegre X V := by
  obtain ⟨b,r,x⟩ := w
  obtain ⟨⟨_,scalars⟩,eq⟩ := hit
  have nm : b+r≠0 := right_ne_zero_of_mul scalars
  let t := r/(b+r)
  let a := b*r/(b+r)
  obtain ⟨A,B,form⟩ := pair_point_xy x
  let X := (b+r) • (A+t • P)
  let V := B+t • Y
  have factor : (b+r) • binarySegre (A+t • P) V=binarySegre X V := by
    funext i;fin_cases i <;> simp [X,binarySegre] <;> ring
  have ordinary : b • binarySegre A B+r • binarySegre (A+P) (B+Y)=W := by
    change b • segreFourValues x+r • segreFourValues (x+segreAxisBlocks false P Y)=_ at eq
    rw [form,rulingBlocks_add] at eq;exact eq
  have dec : W=a • binarySegre P Y+binarySegre X V := by
    rw [add_comm,←factor];exact ((centre_complete b r nm A B P Y).trans ordinary).symm
  exact ⟨a,X,V,div_ne_zero (left_ne_zero_of_mul scalars) nm,dec⟩

/-- Every actual residue point with an invertible output supplies an
admissible scalar and two transverse binary pairs over that same field. -/
theorem segreSplit_invertibleOutput_of_point (P Y : Vec k 2) (W : Vec k 4) (det : segreOutputDet W≠0)
    (w : k × k × Vec k 4) (hit : segrePairOpen (segreAxisBlocks false P Y) W w) :
    ∃ (a : k) (X V : Vec k 2),a≠0 ∧ segreRulingDet X P≠0 ∧ segreRulingDet V Y≠0 ∧ W=a • binarySegre P Y+binarySegre X V := by
  obtain ⟨a,X,V,na,dec⟩ := segreSplit_pencil_of_point P Y W w hit
  rw [dec,det_transverse] at det
  exact ⟨a,X,V,na,right_ne_zero_of_mul (left_ne_zero_of_mul det),right_ne_zero_of_mul det,dec⟩

/-- A singular output with a nonempty nonopposite fibre must share
one of its tensor factors with the nonzero displacement tensor. -/
theorem segreSplit_singularOutput_of_point (P Y : Vec k 2) (np : P≠0) (ny : Y≠0) (W : Vec k 4)
    (det : segreOutputDet W=0) (w : k × k × Vec k 4) (hit : segrePairOpen (segreAxisBlocks false P Y) W w) :
    (∃ V,W=binarySegre P V) ∨ (∃ X,W=binarySegre X Y) := by
  obtain ⟨a,X,V,na,dec⟩ := segreSplit_pencil_of_point P Y W w hit
  apply segreOutputDet_ruling P Y np ny W det
  rw [dec,det_transverse] at det
  have drop : segreRulingDet X P=0 ∨ segreRulingDet V Y=0 :=
    (mul_eq_zero.mp det).imp (fun h ↦ (mul_eq_zero.mp h).resolve_left na) id
  have plus : W+binarySegre P Y=(a+1) • binarySegre P Y+binarySegre X V := by rw [dec,add_smul,one_smul];abel
  rw [plus,det_transverse]
  rcases drop with h|h <;> simp [h]

private def transverseData (P Y X V : Vec k 2) (a s t : k) : k × k × Vec k 4 :=
  (a/t,a/(1-t),segreAxisBlocks false (s • X-t • P) ((t*(1-t)/(a*s)) • V-t • Y))

private theorem transverseData_valid (P Y X V : Vec k 2) (ip : segreRulingDet X P≠0) (iv : segreRulingDet V Y≠0)
    (a s t : k) (na : a≠0) (ns : s≠0) (nt : t≠0) (t1 : t≠1) :
    segrePairOpen (segreAxisBlocks false P Y) (a • binarySegre P Y+binarySegre X V) (transverseData P Y X V a s t) := by
  have n1 := sub_ne_zero.mpr t1.symm
  let z := t*(1-t)/(a*s)
  have nz : z≠0 := div_ne_zero (mul_ne_zero nt n1) (mul_ne_zero na ns)
  have lin (u v : k) (A B : Vec k 2) (ind : segreRulingDet A B≠0) (nu : u≠0) : u • A+v • B≠0 :=
    fun eq ↦ nu (rulingBasis_zero A B ind eq).1
  have shift (u : k) (A B : Vec k 2) : u • A-t • B+B=u • A+(1-t) • B := by rw [sub_smul,one_smul];abel
  change (((segreFourValues (segreAxisBlocks false (s • X-t • P) (z • V-t • Y))≠0 ∧ _) ∧ _) ∧ _)
  dsimp only [transverseData];rw [rulingBlocks_add,shift,shift]
  have init (u : k) (A B : Vec k 2) (ind : segreRulingDet A B≠0) (nu : u≠0) : u • A-t • B≠0 := by
    simpa only [neg_smul,sub_eq_add_neg] using lin u (-t) A B ind nu
  refine ⟨⟨⟨fun eq ↦ ((segreAxis_output_zero ..).mp eq).elim (init s X P ip ns) (init z V Y iv nz),
    fun eq ↦ ((segreAxis_output_zero ..).mp eq).elim (lin s (1-t) X P ip ns) (lin z (1-t) V Y iv nz)⟩,?_⟩,?_⟩
  · have sum : a/t+a/(1-t)=a/(t*(1-t)) := by field_simp;ring
    rw [sum];exact mul_ne_zero (mul_ne_zero (div_ne_zero na nt) (div_ne_zero na n1)) (div_ne_zero na (mul_ne_zero nt n1))
  · funext i;fin_cases i <;> simp [segreAxisBlocks,segreFourValues,binarySegre] <;> field_simp <;> ring

private theorem transverseData_inj (P Y X V : Vec k 2) (na : a≠0) (ip : segreRulingDet X P≠0)
    (s t S T : k) (eq : transverseData P Y X V a s t=transverseData P Y X V a S T) : s=S ∧ t=T := by
  have frac : a/t=a/T := congrArg Prod.fst eq
  have tt : t=T := inv_injective (mul_left_cancel₀ na (by simpa only [div_eq_mul_inv] using frac : a*t⁻¹=a*T⁻¹))
  subst T
  have sides := axis_blocks_injective false (show segreAxisBlocks false (s • X-t • P) ((t*(1-t)/(a*s)) • V-t • Y)=
    segreAxisBlocks false (S • X-t • P) ((t*(1-t)/(a*S)) • V-t • Y) from congrArg (fun v : k × k × Vec k 4 ↦ v.2.2) eq)
  have nx : X≠0 := fun zero ↦ ip (by simp [zero,segreRulingDet])
  have first : s • X=S • X := by linear_combination sides.1
  exact ⟨smul_left_injective k nx first,rfl⟩

private theorem transverseData_surj (P Y X V : Vec k 2) (ip : segreRulingDet X P≠0) (iv : segreRulingDet V Y≠0)
    (a b r : k) (_na : a≠0) (w : Vec k 4) (mem : segrePairOpen (segreAxisBlocks false P Y) (a • binarySegre P Y+binarySegre X V) (b,r,w)) :
    ∃ s t : k,s≠0 ∧ t≠0 ∧ t≠1 ∧ transverseData P Y X V a s t=(b,r,w) := by
  obtain ⟨⟨_,scalars⟩,eq⟩ := mem
  let m := b+r
  have nm : m≠0 := right_ne_zero_of_mul scalars
  have nb := left_ne_zero_of_mul (left_ne_zero_of_mul scalars)
  have nr := right_ne_zero_of_mul (left_ne_zero_of_mul scalars)
  let t := r/m
  have nt : t≠0 := div_ne_zero nr nm
  have rEq : t*m=r := div_mul_cancel₀ _ nm
  have bEq : (1-t)*m=b := by rw [sub_mul,one_mul,rEq];dsimp [m];ring
  have n1 : 1-t≠0 := fun z ↦ nb (bEq.symm.trans (by rw [z,zero_mul]))
  have t1 : t≠1 := fun z ↦ n1 (by rw [z,sub_self])
  obtain ⟨A,B,form⟩ := pair_point_xy w
  have ordinary : b • binarySegre A B+r • binarySegre (A+P) (B+Y)=a • binarySegre P Y+binarySegre X V := by
    change b • segreFourValues w+r • segreFourValues (w+segreAxisBlocks false P Y)=_ at eq
    rw [form,rulingBlocks_add] at eq;exact eq
  let c := b*r/m
  have completed : m • binarySegre (A+t • P) (B+t • Y)+c • binarySegre P Y=a • binarySegre P Y+binarySegre X V :=
    (centre_complete b r nm A B P Y).trans ordinary
  have pencil : m • binarySegre (A+t • P) (B+t • Y)=(a-c) • binarySegre P Y+binarySegre X V := by
    rw [sub_smul];abel_nf at completed ⊢;linear_combination completed
  have value : (a-c)*segreRulingDet X P*segreRulingDet V Y=0 :=
    (det_transverse (a-c) P Y X V).symm.trans ((congrArg segreOutputDet pencil).symm.trans (det_scaled_pure ..))
  have ca : a=c := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp value).resolve_right iv)).resolve_right ip)
  rw [ca,sub_self,zero_smul,zero_add] at pencil
  have alpha : a=m*t*(1-t) := by
    calc
      a = b*r/m := ca
      _ = m*t*(1-t) := by rw [←rEq,←bEq];field_simp [nm]
  have point (i j : Fin 2) : (A+t • P) i*(m • (B+t • Y)) j=X i*V j := by
    have ij := congrFun pencil (rulingEntry false i j)
    change m*segreRulingTensor false (A+t • P) (B+t • Y) _=segreRulingTensor false X V _ at ij
    rw [rulingEntry_value,rulingEntry_value] at ij
    change _*(m*(B+t • Y) j)=_;linear_combination ij
  have nx : X≠0 := fun z ↦ ip (by simp [z,segreRulingDet])
  have nv : V≠0 := fun z ↦ iv (by simp [z,segreRulingDet])
  obtain ⟨s,ns,ax,by'⟩ := tensorFactors nx nv point
  have Aeq : A=s • X-t • P := eq_sub_of_add_eq ax
  have ord : t*(1-t)/(a*s)=(m*s)⁻¹ := by rw [alpha];field_simp
  have Beq : B=(t*(1-t)/(a*s)) • V-t • Y := by
    apply eq_sub_of_add_eq
    funext i
    have read : m*(B i+t*Y i)=s⁻¹*V i := congrFun by' i
    rw [ord];change B i+t*Y i=(m*s)⁻¹*V i
    field_simp [nm,ns] at read ⊢
    linear_combination read
  refine ⟨s,t,ns,nt,t1,Prod.ext ?_ (Prod.ext ?_ ((congrArg₂ (segreAxisBlocks false) Aeq Beq).symm.trans form.symm))⟩
  · change a/t=b
    apply (div_eq_iff nt).mpr;rw [alpha,←bEq];ring
  · change a/(1-t)=r
    apply (div_eq_iff n1).mpr;rw [alpha,←rEq];ring

end DimensionGrowth
