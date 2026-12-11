/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAlignedSums

/-! The proportional fibre in binary bases starting with the two
displacement factors. The central piece and both side pieces are
disjoint even when the proportionality scalar is zero. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

def segreAlignedShift (k : Type) [Field k] : Vec k 4 := ![1,0,1,0]

def segreAlignedOutput (a : k) : Vec k 4 := ![a,0,0,0]

def segreAlignedParameter (a : k) : Option Bool × Vec k 3 → k × k × Vec k 4
  | (none,z) => ((a-z 2)/(z 0*z 1),z 2/((z 0+1)*(z 1+1)),![z 0,0,z 1,0])
  | (some false,z) => (-a/z 0,a/(z 0+1),![z 0,0,z 1,z 2])
  | (some true,z) => (-a/z 0,a/(z 0+1),![z 1,z 2,z 0,0])

def segreAlignedOpen (a : k) : Option Bool × Vec k 3 → Prop
  | (none,z) => segreAlignedMask a z
  | (some _,z) => a≠0 ∧ segreSideMask z

def segreAlignedDecode (w : k × k × Vec k 4) : Option Bool × Vec k 3 :=
  let x := w.2.2
  if x 1≠0 then (some true,![x 2,x 0,x 1])
  else if x 3≠0 then (some false,![x 0,x 2,x 3])
  else (none,![x 0,x 2,w.2.1*((x 0+1)*(x 2+1))])

private def alignedEquations (a b r : k) (x : Vec k 4) : Prop :=
  ((x 0≠0 ∨ x 1≠0) ∧ (x 2≠0 ∨ x 3≠0) ∧ (x 0+1≠0 ∨ x 1≠0) ∧ (x 2+1≠0 ∨ x 3≠0)) ∧
  (b≠0 ∧ r≠0 ∧ b+r≠0) ∧
  (b*(x 0*x 2)+r*((x 0+1)*(x 2+1))=a ∧ (b*x 0+r*(x 0+1))*x 3=0 ∧
   x 1*(b*x 2+r*(x 2+1))=0 ∧ (b+r)*x 1*x 3=0)

private theorem alignedEquations_iff (a b r : k) (x : Vec k 4) :
    segrePairOpen (segreAlignedShift k) (segreAlignedOutput a) (b,r,x) ↔ alignedEquations a b r x := by
  have mask (w : Vec k 4) : segreFourValues w≠0 ↔ (w 0≠0 ∨ w 1≠0) ∧ (w 2≠0 ∨ w 3≠0) := by
    simp only [ne_eq,segreFour_zero_iff,not_or,not_and_or]
  constructor
  · rintro ⟨⟨⟨left,right⟩,br⟩,eq⟩
    obtain ⟨l1,l2⟩ := (mask x).mp left
    have sh := (mask _).mp right
    simp [segreAlignedShift] at sh
    refine ⟨⟨l1,l2,sh⟩,⟨left_ne_zero_of_mul (left_ne_zero_of_mul br),right_ne_zero_of_mul (left_ne_zero_of_mul br),right_ne_zero_of_mul br⟩,?_⟩
    have atI (i : Fin 4) := congrFun eq i
    refine ⟨?_,?_,?_,?_⟩
    · exact atI 0
    · have z := atI 1
      simp [segreFourValues,segreAlignedShift,segreAlignedOutput] at z
      linear_combination z
    · have z := atI 2
      simp [segreFourValues,segreAlignedShift,segreAlignedOutput] at z
      linear_combination z
    · have z := atI 3
      simp [segreFourValues,segreAlignedShift,segreAlignedOutput] at z
      linear_combination z
  · rintro ⟨⟨u,v,u1,v1⟩,⟨nb,nr,ns⟩,h0,h1,h2,h3⟩
    refine ⟨⟨⟨(mask x).mpr ⟨u,v⟩,(mask _).mpr (by simpa [segreAlignedShift] using And.intro u1 v1)⟩,mul_ne_zero (mul_ne_zero nb nr) ns⟩,?_⟩
    funext i;fin_cases i <;> simp [segreFourValues,segreAlignedShift,segreAlignedOutput] <;>
      first | exact h0 | linear_combination h1 | linear_combination h2 | linear_combination h3

private theorem centralScalar_add (a u v s : k) (nu : u≠0) (nv : v≠0) (pu : u+1≠0) (pv : v+1≠0) :
    (a-s)/(u*v)+s/((u+1)*(v+1))=(a*(u+1)*(v+1)-s*(u+v+1))/(u*v*((u+1)*(v+1))) := by
  field_simp;ring

private theorem sideScalar_add (a u : k) (nu : u≠0) (pu : u+1≠0) :
    -a/u+a/(u+1)= -a/(u*(u+1)) := by field_simp;ring

theorem segreAlignedParameter_valid (a : k) (w : Option Bool × Vec k 3) (hit : segreAlignedOpen a w) :
    segrePairOpen (segreAlignedShift k) (segreAlignedOutput a) (segreAlignedParameter a w) := by
  rcases w with ⟨_|s,z⟩
  · rcases hit with ⟨nu,pu,nv,pv,ns,nas,off⟩
    apply (alignedEquations_iff ..).mpr
    change alignedEquations a ((a-z 2)/(z 0*z 1)) (z 2/((z 0+1)*(z 1+1))) ![z 0,0,z 1,0]
    have nb := div_ne_zero nas (mul_ne_zero nu nv)
    have nr := div_ne_zero ns (mul_ne_zero pu pv)
    have ny := (centralScalar_add a _ _ _ nu nv pu pv).trans_ne
      (div_ne_zero off (mul_ne_zero (mul_ne_zero nu nv) (mul_ne_zero pu pv)))
    simp [alignedEquations,nu,pu,nv,pv,nb,nr,ny]
  · rcases hit with ⟨na,nu,pu,ne⟩
    have nb := div_ne_zero (neg_ne_zero.mpr na) nu
    have nr := div_ne_zero na pu
    have ns := (sideScalar_add a _ nu pu).trans_ne (div_ne_zero (neg_ne_zero.mpr na) (mul_ne_zero nu pu))
    cases s <;> apply (alignedEquations_iff ..).mpr <;> simp [alignedEquations,nb,nr,ns,ne,nu,pu] <;>
      field_simp <;> ring

theorem segreAlignedParameter_decode (a : k) (w : Option Bool × Vec k 3) (hit : segreAlignedOpen a w) :
    segreAlignedDecode (segreAlignedParameter a w)=w := by
  have vec (z : Vec k 3) : ![z 0,z 1,z 2]=z := funext fun i ↦ by fin_cases i <;> rfl
  rcases w with ⟨_|s,z⟩
  · rcases hit with ⟨_,pu,_,pv,_⟩
    simp [segreAlignedDecode,segreAlignedParameter,mul_ne_zero pu pv,vec]
  · rcases hit with ⟨_,_,_,ne⟩
    cases s <;> simp [segreAlignedDecode,segreAlignedParameter,ne,vec]

private theorem alignedSideRecover (a b r u v : k) (naEq : b*(u*v)+r*((u+1)*(v+1))=a)
    (van : b*u+r*(u+1)=0) (_nb : b≠0) (nr : r≠0) (nu : u≠0) (pu : u+1≠0) :
    a≠0 ∧ -a/u=b ∧ a/(u+1)=r := by
  have ar : a=r*(u+1) := by linear_combination v*van-naEq
  exact ⟨ar.trans_ne (mul_ne_zero nr pu),(div_eq_iff nu).mpr (by linear_combination -ar-van),
    (div_eq_iff pu).mpr ar⟩

theorem segreAlignedParameter_cover (a : k) (w : k × k × Vec k 4)
    (hit : segrePairOpen (segreAlignedShift k) (segreAlignedOutput a) w) :
    segreAlignedOpen a (segreAlignedDecode w) ∧ segreAlignedParameter a (segreAlignedDecode w)=w := by
  obtain ⟨b,r,x⟩ := w
  obtain ⟨⟨firstLeft,firstRight,lastLeft,lastRight⟩,⟨nb,nr,ns⟩,eq,second,third,fourth⟩ :=
    (alignedEquations_iff a b r x).mp hit
  have xy : x 1=0 ∨ x 3=0 := (mul_eq_zero.mp fourth).imp (fun z ↦ (mul_eq_zero.mp z).resolve_left ns) id
  by_cases i : x 1≠0
  · have j := xy.resolve_left i
    have nu := firstRight.resolve_right (not_not.mpr j)
    have pu := lastRight.resolve_right (not_not.mpr j)
    have van := (mul_eq_zero.mp third).resolve_left i
    have alt : b*(x 2*x 0)+r*((x 2+1)*(x 0+1))=a := by linear_combination eq
    obtain ⟨na,be,re⟩ := alignedSideRecover a b r (x 2) (x 0) alt van nb nr nu pu
    simp only [segreAlignedDecode,ite_eq_left i]
    exact ⟨⟨na,nu,pu,i⟩,Prod.ext be (Prod.ext re (funext fun t ↦ by fin_cases t <;> first | rfl | exact j.symm))⟩
  · have iz := not_ne_iff.mp i
    have nu := firstLeft.resolve_right i
    have pu := lastLeft.resolve_right i
    by_cases j : x 3≠0
    · have van := (mul_eq_zero.mp second).resolve_right j
      obtain ⟨na,be,re⟩ := alignedSideRecover a b r (x 0) (x 2) eq van nb nr nu pu
      simp only [segreAlignedDecode,ite_eq_right i,ite_eq_left j]
      exact ⟨⟨na,nu,pu,j⟩,Prod.ext be (Prod.ext re (funext fun t ↦ by fin_cases t <;> first | rfl | exact iz.symm))⟩
    · have jz := not_ne_iff.mp j
      have nv := firstRight.resolve_right j
      have pv := lastRight.resolve_right j
      let t := r*((x 0+1)*(x 2+1))
      have nt : t≠0 := mul_ne_zero nr (mul_ne_zero pu pv)
      have bt : a-t=b*(x 0*x 2) := by dsimp only [t];linear_combination -eq
      have be : (a-t)/(x 0*x 2)=b := (div_eq_iff (mul_ne_zero nu nv)).mpr bt
      have re : t/((x 0+1)*(x 2+1))=r := mul_div_cancel_right₀ _ (mul_ne_zero pu pv)
      have off : a*(x 0+1)*(x 2+1)-t*(x 0+x 2+1)≠0 := by
        intro zero
        have h := centralScalar_add a (x 0) (x 2) t nu nv pu pv
        rw [zero,zero_div,be,re] at h
        exact ns h
      simp only [segreAlignedDecode,ite_eq_right i,ite_eq_right j]
      exact ⟨⟨nu,pu,nv,pv,nt,bt.trans_ne (mul_ne_zero nb (mul_ne_zero nu nv)),off⟩,
        Prod.ext be (Prod.ext re (funext fun h ↦ by fin_cases h <;> first | rfl | exact iz.symm | exact jz.symm))⟩

end DimensionGrowth
