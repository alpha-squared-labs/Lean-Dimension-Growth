/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagMinors
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! A codimension-four totally isotropic space splits each eighth-order
minor into two frame determinants. A rank drop on each frame contributes
a double hyperplane factor independently. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

private def splitFrame {R : Type} [CommRing R] {n : ℕ} (e : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (W : Matrix (Fin 4) (Fin n) R) (J : Matrix (Fin n) (Fin 4) R) (D M : Mat R n) :
    Matrix (Fin 8) (Fin n) R := (fromRows W (Jᵀ*M*D)).submatrix e id

private theorem splitFrame_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
    (e : Fin 8 ≃ Fin 4 ⊕ Fin 4) (W : Matrix (Fin 4) (Fin n) R) (J : Matrix (Fin n) (Fin 4) R)
    (D M : Mat R n) :
    (splitFrame e W J D M).map φ=splitFrame e (W.map φ) (J.map φ) (D.map φ) (M.map φ) := by
  ext i j
  rcases hi : e i with a|b
  · simp [splitFrame,Matrix.map_apply,hi]
  · simp [splitFrame,Matrix.map_apply,hi,Matrix.mul_apply]

private theorem splitFrame_apply {k : Type} [Field k] {n : ℕ} (e : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (W : Matrix (Fin 4) (Fin n) k) (J : Matrix (Fin n) (Fin 4) k) (D M : Mat k n) (v : Vec k n) :
    splitFrame e W J D M *ᵥ v=(Sum.elim (W*ᵥv) (Jᵀ*ᵥ(M*ᵥ(D*ᵥv)))) ∘ e := by
  funext i
  rcases hi : e i with a|b
  · simp [splitFrame,Matrix.mulVec,hi,dotProduct]
  · simp [splitFrame,Matrix.mulVec,hi,Matrix.mulVec_mulVec,Matrix.mul_assoc]

private theorem splitFrame_affine {k : Type} [Field k] {n : ℕ} (e : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (W : Matrix (Fin 4) (Fin n) k) (J : Matrix (Fin n) (Fin 4) k) (D M Q : Mat k n) (t : k) :
    splitFrame e W J D (M-t • Q)=splitFrame e W J D M-t • (splitFrame e W J D Q-splitFrame e W J D 0) := by
  ext i j
  rcases hi : e i with a|b <;>
    simp [splitFrame,hi,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]

private theorem splitFrame_two {k : Type} [Field k] [Infinite k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (a : Vec k n) (nz : a≠0)
    (e : Fin 8 ≃ Fin 4 ⊕ Fin 4) (W : Matrix (Fin 4) (Fin n) k) (J : Matrix (Fin n) (Fin 4) k)
    (D : Mat k n) (cols : Fin 8 → Fin n)
    (low : ∀ x : Vec k n,a ⬝ᵥ x=0 → (splitFrame e W J D (hessian F x)).rank≤6) :
    (linForm a)^2 ∣ ((splitFrame e (W.map C) (J.map C) (D.map C)
      (Matrix.of fun i j ↦ pderiv i (pderiv j F))).submatrix id cols).det := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  let u : Vec k n := Pi.single i (a i)⁻¹
  change a i≠0 at hi
  have one : a ⬝ᵥ u=1 := by simp [u,hi]
  let T (x) := (splitFrame e W J D (hessian F x)).submatrix id cols
  let P := (splitFrame e (W.map C) (J.map C) (D.map C)
    (Matrix.of fun i j ↦ pderiv i (pderiv j F))).submatrix id cols
  have ev (x) : P.map (eval x)=T x := by
    change ((splitFrame e (W.map C) (J.map C) (D.map C) (Matrix.of fun i j ↦ pderiv i (pderiv j F))).map (eval x)).submatrix id cols=_
    rw [splitFrame_map]
    simp [Matrix.map_map,Function.comp_def,T,hessian]
    rfl
  let B := (T u-T 0).map (C : k →+* Poly k n)
  let A := P-linForm a • B
  change (linForm a)^2∣P.det
  rw [show P=linForm a • B+A by dsimp only [A];abel]
  apply det_dvd_of_lowRankSpecializations (r:=6)
  intro x
  let t := a ⬝ᵥ x
  have val : eval x (linForm a)=t := by simp [linForm,t,dotProduct]
  have zero : a ⬝ᵥ (x-t • u)=0 := by rw [dotProduct_sub,dotProduct_smul,one,smul_eq_mul,mul_one,sub_self]
  have ha : (hessian F (x-t • u))=hessian F x-t • hessian F u := by simp only [←cubicHessianMap_apply hom,map_sub,map_smul]
  have h0 : hessian F 0=0 := by rw [←cubicHessianMap_apply hom,map_zero]
  have eq : A.map (eval x)=T (x-t • u) := by
    change _=(splitFrame e W J D (hessian F (x-t • u))).submatrix id cols
    rw [ha,splitFrame_affine,← h0]
    ext i j
    change eval x (P i j-linForm a*MvPolynomial.C ((T u-T 0) i j))=_
    rw [map_sub,map_mul,eval_C,val,show eval x (P i j)=T x i j from congrFun (congrFun (ev x) i) j]
    rfl
  rw [eq]
  exact ((splitFrame e W J D (hessian F (x-t • u))).rank_submatrix_le id cols).trans (low _ zero)

private theorem splitFrame_product {k : Type} [Field k] {n : ℕ} (e : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (W : Matrix (Fin 4) (Fin n) k) (J : Matrix (Fin n) (Fin 4) k) (M : Mat k n) (sym : M.IsSymm)
    (D : Mat k n) (eq : D=1-J*W) (zero : Dᵀ*M*D=0) :
    (splitFrame e W J 1 M)ᵀ*splitFrame (e.trans (Equiv.sumComm _ _)) W J D M=M := by
  have flip : splitFrame (e.trans (Equiv.sumComm _ _)) W J D M=(fromRows (Jᵀ*M*D) W).submatrix e id := by
    ext i j
    rcases h : e i with a|b <;> simp [splitFrame,h]
  rw [flip,splitFrame,Matrix.transpose_submatrix,←Matrix.submatrix_mul _ _ _ _ _ e.bijective,
    Matrix.transpose_fromRows,Matrix.fromCols_mul_fromRows,Matrix.submatrix_id_id]
  rw [Matrix.mul_one,Matrix.transpose_mul,sym.eq,Matrix.transpose_transpose]
  have diff : J*W=1-D := by rw [eq];abel
  have left : Wᵀ*Jᵀ=1-Dᵀ := by rw [←Matrix.transpose_mul,diff,Matrix.transpose_sub,Matrix.transpose_one]
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,left,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,
    zero,sub_zero,Matrix.mul_assoc,diff,Matrix.mul_sub,Matrix.mul_one]
  abel

/-- A rational codimension-four isotropic space and a codimension-at-most-six
common kernel along a hyperplane force a fourth power in every order-eight
minor. Repeated indices and extra vertex coordinates are allowed. -/
theorem splitHessian_fourthFactor {k : Type} [Field k] [Infinite k] {n : ℕ} (F : Poly k n)
    (hom : F.IsHomogeneous 3) (U : Submodule k (Vec k n)) (dim : finrank k U+4=n)
    (iso : ∀ x (u : Vec k n),u∈U → ∀ v∈U,u ⬝ᵥ hessian F x *ᵥ v=0)
    (a : Vec k n) (nz : a≠0) (drop : ∀ x : Vec k n,a ⬝ᵥ x=0 →
      ∃ S : Submodule k (Vec k n), S≤U ∧ S≤(hessian F x).mulVecLin.ker ∧ n≤finrank k S+6)
    (rows cols : Fin 8 → Fin n) :
    (linForm a)^4 ∣ (Matrix.of fun i j ↦ pderiv (rows i) (pderiv (cols j) F)).det := by
  classical
  have qdim := U.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at qdim
  let B := (finBasisOfFinrankEq k (Vec k n ⧸ U) (show finrank k (Vec k n ⧸ U)=4 by omega)).equivFun
  let N := B.toLinearMap.comp U.mkQ
  have onto : Function.Surjective N := B.surjective.comp U.mkQ_surjective
  obtain ⟨R,right⟩ := N.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let W := N.toMatrix'
  let J := R.toMatrix'
  let D : Mat k n := 1-J*W
  have wker (v : Vec k n) : W*ᵥv=0 ↔ v∈U := by
    rw [show W*ᵥv=B (U.mkQ v) from N.toMatrix'_mulVec v,B.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero U
  have pro (v : Vec k n) : D*ᵥv=v-R (N v) := by
    rw [show D=1-J*W from rfl,sub_mulVec,one_mulVec,←mulVec_mulVec,N.toMatrix'_mulVec,R.toMatrix'_mulVec]
  have maps (v : Vec k n) : D*ᵥv∈U := by
    rw [←wker,pro,N.toMatrix'_mulVec,map_sub,show N (R (N v))=N v from DFunLike.congr_fun right _,sub_self]
  have fix (v : Vec k n) (hv : v∈U) : D*ᵥv=v := by
    rw [pro,←N.toMatrix'_mulVec,(wker v).mpr hv,map_zero,sub_zero]
  have low (e : Fin 8 ≃ Fin 4 ⊕ Fin 4) (V : Mat k n) (acts : ∀ v∈U,V*ᵥv=v) (x : Vec k n) (hx : a ⬝ᵥ x=0) :
      (splitFrame e W J V (hessian F x)).rank≤6 := by
    obtain ⟨S,sub,ker,size⟩ := drop x hx
    let A := splitFrame e W J V (hessian F x)
    have inc : S≤A.mulVecLin.ker := by
      intro v hv
      change splitFrame e W J V (hessian F x)*ᵥv=0
      rw [splitFrame_apply,(wker v).mpr (sub hv),acts v (sub hv),show hessian F x *ᵥ v=0 from ker hv,mulVec_zero]
      funext i
      change Sum.elim (0 : Vec k 4) (0 : Vec k 4) (e i)=0
      cases e i <;> rfl
    have le := Submodule.finrank_mono inc
    have rk := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at rk
    change A.rank+finrank k A.mulVecLin.ker=n at rk
    change finrank k S≤finrank k A.mulVecLin.ker at le
    change A.rank≤6
    omega
  let e := (finSumFinEquiv (m:=4) (n:=4)).symm
  let e' := e.trans (Equiv.sumComm _ _)
  let H : Mat (Poly k n) n := Matrix.of fun i j ↦ pderiv i (pderiv j F)
  let frame (q : Fin 8 ≃ Fin 4 ⊕ Fin 4) (V : Mat k n) := splitFrame q (W.map C) (J.map C) (V.map C) H
  have value (q V) (x : Vec k n) : (frame q V).map (eval x)=splitFrame q W J V (hessian F x) := by
    rw [show frame q V=splitFrame q _ _ _ H from rfl,splitFrame_map]
    congr 1
    all_goals ext i j; simp
  have identity : (frame e 1)ᵀ*(frame e' D)=H := by
    apply Matrix.ext
    intro i j
    apply MvPolynomial.funext
    intro x
    change (((frame e 1)ᵀ * frame e' D).map (eval x)) i j=(hessian F x) i j
    rw [Matrix.map_mul,Matrix.transpose_map,value,value,splitFrame_product e W J _ (hessian_isSymm F x) D rfl]
    ext i j
    let u : Vec k n := Pi.single i 1
    let v : Vec k n := Pi.single j 1
    have p := iso x (D*ᵥu) (maps u) (D*ᵥv) (maps v)
    have h : u ⬝ᵥ (Dᵀ*hessian F x*D)*ᵥv=0 := by
      rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
      exact p
    simpa [u,v] using h
  let T := (frame e 1).submatrix id rows
  let Z := (frame e' D).submatrix id cols
  have product : (Matrix.of fun i j ↦ pderiv (rows i) (pderiv (cols j) F))=Tᵀ*Z := by
    change H.submatrix rows cols=_
    rw [←identity,Matrix.submatrix_mul _ _ rows id cols Function.bijective_id]
    rfl
  rw [product,Matrix.det_mul,Matrix.det_transpose,show (4:ℕ)=2+2 by decide,pow_add]
  exact mul_dvd_mul (splitFrame_two hom a nz e W J 1 rows (low e 1 fun _ _ ↦ one_mulVec _))
    (splitFrame_two hom a nz e' W J D cols (low e' D fix))

end DimensionGrowth
