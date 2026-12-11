/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryPolarClasses
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTernaryDiscriminant
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSixCoordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-! Read all four coefficients of the ternary polar on the original-field
singular kernel. Its mixed coefficient gives the binary difference classes;
the other low-rank component has a fixed original-field factor. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The polynomial identities and the rank test refer to the same four
linear coefficient functionals on the original domain. -/
theorem elevenThreeHeavy_originalPolarCoefficients {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {G : Poly K 9} (w : Vec ℝ 9) (L : Vec K n →ₗ[K] Vec K 9)
    (sur : Function.Surjective L) (hom : F.IsHomogeneous 3) (values : ∀ x,eval x F=eval (L x) G)
    (mask : Submodule.span K (Set.range (fun i : Fin 3 ↦ pderiv (Tuple.sort w (Fin.natAdd 6 i)) G))≤
      elevenThreeHeavySpan K (Tuple.sort w)) :
    let σ := Tuple.sort w
    let S := (sortedRows L w 6 (by decide)).ker
    ∃ f : S →ₗ[K] Vec K 4, (∀ h : S,∀ x,
      eval x (polar F h.val)=(f h 0)*(L x (σ 0))^2+(f h 1)*(L x (σ 0)*L x (σ 1))+
        (f h 2)*(L x (σ 0)*L x (σ 2))+(f h 3)*(L x (σ 1))^2) ∧
      ∀ h : S,(hessian F h.val).rank≤2 ↔ f h 2=0 ∨ f h 3=0 := by
  intro σ S
  let D := Fintype.linearCombination K (fun i ↦ pderiv i G)
  let Q := D.comp (L.comp S.subtype)
  have mem (h : S) : Q h∈elevenThreeHeavySpan K σ := by
    change D (L h.val)∈_
    rw [Fintype.linearCombination_apply]
    apply Submodule.sum_mem
    intro j _
    by_cases first : (σ.symm j).val<6
    · let i : Fin 6 := ⟨_,first⟩
      have vanish := congrFun (show sortedRows L w 6 (by decide) h.val=0 from h.property) i
      change L h.val (σ (σ.symm j))=0 at vanish
      rw [σ.apply_symm_apply] at vanish
      rw [vanish,zero_smul];exact Submodule.zero_mem _
    let a : Fin 3 := ⟨(σ.symm j).val-6,by have := (σ.symm j).isLt;omega⟩
    have eq : Fin.natAdd 6 a=σ.symm j := Fin.ext (by change 6+((σ.symm j).val-6)=(σ.symm j).val;omega)
    apply Submodule.smul_mem
    apply mask
    exact Submodule.subset_span ⟨a,by change pderiv (σ (Fin.natAdd 6 a)) G=pderiv j G;rw [eq,σ.apply_symm_apply]⟩
  let ev (y : Vec K 3) := (aeval (R:=K) (ternaryProbe σ y)).toLinearMap.comp Q
  let f : S →ₗ[K] Vec K 4 := LinearMap.pi ![ev ![1,0,0],ev ![1,1,0]-ev ![1,0,0]-ev ![0,1,0],
    ev ![1,0,1]-ev ![1,0,0],ev ![0,1,0]]
  have repr (h : S) : ∀ x,eval x (Q h)=eval (ternaryCoordinates K σ x) (ternaryMember (f h)) := by
    obtain ⟨v,fit⟩ := ternaryRepresentation σ (mem h)
    have val (y : Vec K 3) : ev y h=eval y (ternaryMember v) :=
      (fit (ternaryProbe σ y)).trans (by rw [ternaryProbe_coordinates])
    have same : f h=v := by
      funext i
      fin_cases i <;> simp [f,val,ternaryMember]
      ring
    simpa only [same] using fit
  have pull : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have eq (h : S) (x) : eval x (polar F h.val)=eval (L x) (Q h) := by rw [pull,polar_linearPullback,eval_linearPullback];rfl
  refine ⟨f,fun h x ↦ ?_,fun h ↦ ?_⟩
  · rw [eq,repr]
    simp only [ternaryMember,map_add,map_mul,map_pow,eval_C,eval_X]
    rfl
  · have r0 := surjectiveQuotient_effective L sur (eq h)
    have r1 := surjectiveQuotient_effective (ternaryCoordinates K σ) (fun y ↦ ⟨_,ternaryProbe_coordinates σ y⟩) (repr h)
    rw [←cubicHessianMap_apply hom]
    change (quadricHessian K n (polar F h.val)).rank≤2 ↔ _
    rw [quadricHessian_rank_effective (cubicPolar_homogeneous hom h.val),r0,r1,ternaryMember_rank]

/-- A row of the actual arithmetic quotient frame has polynomial height,
with the same coefficient and width normalization as the source cubic. -/
private theorem ternaryFrame_rowHeight {K : Type} [Field K] [NumberField K] {n s : ℕ}
    {F : Poly K n} {G : Poly K s} {A : ℝ} (one : 1≤A) (w : Vec ℝ s)
    (L : Vec K n →ₗ[K] Vec K s) (weights : normalWeights G w)
    (box : ∀ B≥(1:ℝ),L '' integralBox K n B⊆rectBox (fun i ↦ A*B*(A*coeffHeight F)^(w i))) (i : Fin s) :
    Height.mulHeight (L.toMatrix'.row i)≤A^2*coeffHeight F := by
  have unit : 1≤A*coeffHeight F := one_le_mul_of_one_le_of_one_le one (Height.one_le_mulHeight _)
  let T := A*(A*coeffHeight F)^(w i)
  have tu : 1≤T := one_le_mul_of_one_le_of_one_le one (Real.one_le_rpow unit (weights.1 i).1)
  have ht : Height.mulHeight (L.toMatrix'.row i)≤T := by
    apply height_of_integralWidth _ tu
    intro j
    have ej : Pi.single j (1:K)∈integralBox K n 1 := by
      constructor
      · intro l;by_cases e : l=j <;> simp [e,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
      · intro l v;by_cases e : l=j <;> simp [e,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
    change integralWidth (L (Pi.single j 1) i) _
    simpa only [mul_one] using box 1 le_rfl ⟨_,ej,rfl⟩ i
  exact ht.trans (calc T ≤ A*(A*coeffHeight F)^((1:ℝ)) := mul_le_mul_of_nonneg_left
                              (Real.rpow_le_rpow_of_exponent_le unit (weights.1 i).2) (zero_le_one.trans one)
                       _ = _ := by rw [Real.rpow_one];ring)

theorem elevenThreeHeavy_prefixCost {w : Vec ℝ 9} (nonneg : 0≤w (Tuple.sort w 0))
    (four : w (Tuple.sort w 0)+2*w (Tuple.sort w 5)≤1) :
    (∑ i : Fin 6,w (Tuple.sort w ⟨i.val,by omega⟩))≤5/2 := by
  let σ := Tuple.sort w
  let u := w ∘ σ
  have order : Monotone u := Tuple.monotone_sort w
  have sum : (∑ i : Fin 6,w (σ ⟨i.val,by omega⟩))=u 0+u 1+u 2+u 3+u 4+u 5 := by
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];rfl
  rw [sum];change u 0+2*u 5≤1 at four
  have p0 : 0≤u 0 := nonneg
  linarith only [four,p0,order (by decide : (1:Fin 9)≤5),order (by decide : (2:Fin 9)≤5),
    order (by decide : (3:Fin 9)≤5),order (by decide : (4:Fin 9)≤5)]

/-- Count the complement of the common-factor classes when the six light
rows have enough height budget for representatives of the original classes. -/
theorem ternaryPolar_exceptCommonFactor (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n) (A η : ℝ)
    (one : 1≤A) (pos : 0<η) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (G : Poly K 9) (w : Vec ℝ 9) (L : Vec K n →ₗ[K] Vec K 9) (B : ℝ),
      geoForm 3 F → singularCodim F 3 → 2≤B → coeffHeight F≤B → (coeffHeight F)^(5/2:ℝ)≤B^(n-8) → shortFree F B →
      Function.Surjective L → (∀ x,eval x F=eval (L x) G) → normalWeights G w →
      (∀ b≥(1:ℝ),L '' integralBox K n b⊆rectBox (fun i ↦ A*b*(A*coeffHeight F)^(w i))) →
      let σ := Tuple.sort w
      w (σ 0)+2*w (σ 5)≤1 → 1<w (σ 0)+2*w (σ 6) →
      Submodule.span K (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan K σ →
      let S := (sortedRows L w 6 (by decide)).ker
      let a := L.toMatrix'.row (σ 0)
      ∃ W : Submodule K (Vec K n), W≤S ∧ (∃ l : W →ₗ[K] Vec K n,∀ h : W,polar F h.val=linForm a*linForm (l h)) ∧
        CardBound ((zeroBox F B) \ polarClassPointsIn S W (zeroBox F B)) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨p,pu,prices⟩ := sortedRows_ker_price K n 9 6 (by decide) A (5/2) one (by norm_num)
  let D := max p (A^2)
  have du : 1≤D := pu.trans (le_max_left ..)
  obtain ⟨g,hg,regular⟩ := regularPolarClass_count K n η pos
  obtain ⟨b,hb,binary⟩ := binaryRadical_classPoints K n (by omega) D η du pos
  refine ⟨g+b,add_pos hg hb,?_⟩
  intro F G w L B geo cod big fh budget free sur values weights box σ four heavy mask S a
  let Y := zeroBox F B
  let T := (sortedRows L w 2 (by decide)).ker
  let r (i : Fin 9) := L.toMatrix'.row (σ i)
  have read (i : Fin 9) (x : Vec K n) : r i ⬝ᵥ x=L x (σ i) := congrFun (L.toMatrix'_mulVec x) _
  have tpair (x : Vec K n) : x∈T ↔ L x (σ 0)=0 ∧ L x (σ 1)=0 := by
    change (sortedRows L w 2 (by decide) x=0) ↔ _
    exact ⟨fun h ↦ ⟨congrFun h 0,congrFun h 1⟩,fun h ↦ funext fun i ↦ by fin_cases i;exact h.1;exact h.2⟩
  have st : S≤T := fun x hx ↦ (tpair x).mpr ⟨congrFun (show sortedRows L w 6 (by decide) x=0 from hx) 0,
    congrFun (show sortedRows L w 6 (by decide) x=0 from hx) 1⟩
  have joint : (dotProductEquiv K _ (r 0)).ker⊓(dotProductEquiv K _ (r 1)).ker=T := by
    ext x
    change (r 0 ⬝ᵥ x=0 ∧ r 1 ⬝ᵥ x=0) ↔ x∈T
    rw [read,read,tpair]
  have td : finrank K T+2=n := by
    let N := sortedRows L w 2 (by decide)
    have e := N.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (sortedRows_surjective L w 2 (by decide) sur),finrank_top,finrank_fin_fun,finrank_fin_fun] at e
    change 2+finrank K T=n at e
    omega
  obtain ⟨f,forms,low⟩ := elevenThreeHeavy_originalPolarCoefficients w L sur geo.1 values mask
  let V (i : Fin 4) := (((LinearMap.proj i).comp f).ker).map S.subtype
  have vs (i) : V i≤S := by rintro _ ⟨h,_,rfl⟩;exact h.property
  have inV (i) (x : S) : x.val∈V i ↔ f x i=0 := by
    constructor
    · rintro ⟨y,hy,e⟩;have eq : y=x := Subtype.ext e;exact eq ▸ hy
    · intro hx;exact ⟨x,hx,rfl⟩
  let W := V 3
  let j := Submodule.inclusion (vs 3)
  let k (i : Fin 4) := ((LinearMap.proj i).comp f).comp j
  let l := (k 0).smulRight (r 0)+(k 1).smulRight (r 1)+(k 2).smulRight (r 2)
  have factors (h : W) : polar F h.val=linForm a*linForm (l h) := by
    apply MvPolynomial.funext
    intro x
    have zero := (inV 3 (j h)).mp h.property
    have value (v) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
    rw [show polar F h.val=polar F (j h).val from rfl,forms,zero,zero_mul,add_zero,map_mul,value,value]
    change _=r 0 ⬝ᵥ x*((((k 0) h) • (r 0)+((k 1) h) • (r 1)+((k 2) h) • (r 2)) ⬝ᵥ x)
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,read]
    change _=L x (σ 0)*(f (j h) 0*L x (σ 0)+f (j h) 1*L x (σ 1)+f (j h) 2*L x (σ 2))
    ring
  refine ⟨W,vs 3,⟨l,factors⟩,?_⟩
  have sing := nineVariable_sortedRows_singular (m:=6) (by decide) L sur geo values weights heavy
  have cover := polarClasses_twoSubspaces F S (V 2) W Y (fun h hs small ↦
    ((low ⟨h,hs⟩).mp small).imp ((inV 2 ⟨h,hs⟩).mpr) ((inV 3 ⟨h,hs⟩).mpr))
  have rad : V 2≤pencilTangentRadical F T := by
    rintro _ ⟨h,hh,rfl⟩
    refine (mem_pencilTangentRadical ..).mpr ⟨st h.property,?_⟩
    intro x xt
    change hessian F x*ᵥh.val=0
    rw [cubicHessian_mul_swap geo.1,←show quadricHessian K n (polar F h.val)=hessian F h.val from cubicHessianMap_apply geo.1 _]
    apply (quadric_translate_iff _ (cubicPolar_homogeneous geo.1 _) x).mp
    intro y
    obtain ⟨z0,z1⟩ := (tpair x).mp xt
    have zero : f h 2=0 := hh
    dsimp only [σ] at z0 z1
    simp [forms h,map_add,z0,z1,zero]
  have cost := elevenThreeHeavy_prefixCost (weights.1 _).1 four
  obtain ⟨dim,price⟩ := prices F L w sur box cost
  change finrank K S+6=n at dim
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have money : planeHeight S≤D*B^(finrank K S-2) := by
    rw [show finrank K S-2=n-8 by omega]
    exact price.trans (mul_le_mul (le_max_left ..) budget (Real.rpow_nonneg (Height.mulHeight_pos _).le _) (zero_le_one.trans du))
  have wide : B≤B^D := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le bo du)
  have framePrice (i) : Height.mulHeight (r i)≤D*B^D := (ternaryFrame_rowHeight one w L weights box (σ i)).trans
    (mul_le_mul (le_max_right ..) (fh.trans wide) (Height.mulHeight_pos _).le (zero_le_one.trans du))
  have c := binary F S (V 2) T (r 0) (r 1) B Y geo cod big free Set.Subset.rfl sing (by omega) money (vs 2)
    rad td joint (framePrice 0) (framePrice 1) ((fh.trans wide).trans (le_mul_of_one_le_left (Real.rpow_nonneg bp.le _) du))
  have all := ((regular F S B Y geo.1 sing big Set.Subset.rfl).union c).subset (S:=Y \ polarClassPointsIn S W Y) (by
    intro x hx;exact (cover hx.1).resolve_right hx.2)
  exact all.weaken (le_of_eq (add_mul g b _).symm)

/-- In the eleven-coordinate ternary case all points outside the common-factor
difference classes satisfy the original box bound. The residual class space
and the factor map are defined over the ground number field. -/
theorem elevenThreeHeavy_exceptCommonFactor (K : Type) [Field K] [NumberField K] (A η : ℝ)
    (one : 1≤A) (pos : 0<η) :
    ∃ C>(0:ℝ),∀ (F : Poly K 11) (G : Poly K 9) (w : Vec ℝ 9) (L : Vec K 11 →ₗ[K] Vec K 9) (B : ℝ),
      geoForm 3 F → singularCodim F 3 → 2≤B → coeffHeight F≤B → shortFree F B →
      Function.Surjective L → (∀ x,eval x F=eval (L x) G) → normalWeights G w →
      (∀ b≥(1:ℝ),L '' integralBox K 11 b⊆rectBox (fun i ↦ A*b*(A*coeffHeight F)^(w i))) →
      let σ := Tuple.sort w
      w (σ 0)+2*w (σ 5)≤1 → 1<w (σ 0)+2*w (σ 6) →
      Submodule.span K (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan K σ →
      let S := (sortedRows L w 6 (by decide)).ker
      let a := L.toMatrix'.row (σ 0)
      ∃ W : Submodule K (Vec K 11), W≤S ∧ (∃ l : W →ₗ[K] Vec K 11,∀ h : W,polar F h.val=linForm a*linForm (l h)) ∧
        CardBound ((zeroBox F B) \ polarClassPointsIn S W (zeroBox F B)) (C*B^(9+η)) := by
  obtain ⟨C,cp,count⟩ := ternaryPolar_exceptCommonFactor K 11 (by decide) A η one pos
  refine ⟨C,cp,?_⟩
  intro F G w L B geo cod two height free
  have cap : (coeffHeight F)^(5/2:ℝ)≤B^(11-8:ℕ) :=
    (Real.rpow_le_rpow (Height.mulHeight_pos _).le height (by norm_num)).trans (by
      rw [show B^(11-8:ℕ)=B^(3:ℝ) from (Real.rpow_natCast B 3).symm]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  simpa only [Nat.cast_ofNat,show (11:ℝ)-2=9 by norm_num] using count F G w L B geo cod two height cap free

end DimensionGrowth
