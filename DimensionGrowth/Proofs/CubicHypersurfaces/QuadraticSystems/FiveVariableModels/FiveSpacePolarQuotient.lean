/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Funext

/-! Descent of the five-space polar test along the original quotient.
The test itself excludes a vertex direction transverse to the five-space. -/

public noncomputable section
open Matrix Module MvPolynomial Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

omit [CharZero k] in
private theorem polarTest_kernel_zero {F : Poly k n} {G : Poly k m} (L : Vec k n →ₗ[k] Vec k m)
    (eq : F = linearPullback L G) {v : Vec k n} (hv : v ∈ L.ker) : polar F v = 0 := by
  rw [eq,polar_linearPullback,LinearMap.mem_ker.mp hv]
  simp [polar]

/-- A vertex outside H would annihilate a nonzero transverse Gram
entry. A vertex in H outside S would give a zero test covector on S. -/
theorem polarTest_quotientKernel {F : Poly k n} (hom : F.IsHomogeneous 3) {G : Poly k m}
    (L : Vec k n →ₗ[k] Vec k m) (eq : F = linearPullback L G) {A S H : Submodule k (Vec k n)}
    {R : ℕ} (flag : normalFlag F A S H R) (test : polarTest F A S H) (proper : S < H) :
    LinearMap.ker L ≤ S := by
  classical
  obtain ⟨v,vH,vS⟩ : ∃ v ∈ H, v ∉ S := Set.not_subset.mp proper.not_ge
  obtain ⟨_,_,D,desc,_,z,_,u,uD,nd,_⟩ := test v vH vS
  have onS (i) : u i ∈ S := by
    have mem : u i ∈ (D : Set _) := uD i
    rw [desc] at mem
    exact mem.1
  rw [restrictedPolarJacobian] at nd
  obtain ⟨i,j,entry⟩ : ∃ i j, cubicMixedPolar F z (u i) (u j) ≠ 0 := by
    by_contra! all
    have e : Matrix.of (fun i j ↦ cubicMixedPolar F z (u i) (u j)) = 0 := Matrix.ext all
    exact nd (by rw [e,Matrix.det_zero])
  obtain ⟨f,Q,ker,form⟩ := normalFlag_mixedPolar hom flag
  rw [form _ _ (onS _) _ (onS _)] at entry
  have keep := right_ne_zero_of_mul entry
  intro h hh
  have zero := polarTest_kernel_zero L eq hh
  have inH : h ∈ H := by
    have van : cubicMixedPolar F h (u i) (u j) = 0 := by rw [cubicMixedPolar,zero]; simp [polar]
    rw [form _ _ (onS _) _ (onS _)] at van
    rw [← ker]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp van).resolve_right keep)).resolve_left (by norm_num)
  by_contra out
  obtain ⟨w,_,U,set,dim,_⟩ := test h inH out
  have same : U = S := by
    ext x
    rw [← SetLike.mem_coe,set,zero]; simp [polar]
  rw [same] at dim; omega

omit [CharZero k] in
/-- For every subspace containing the kernel, the rank of its image
drops by precisely the full kernel dimension. -/
theorem quotientImage_finrank {L : Vec k n →ₗ[k] Vec k m} {U : Submodule k (Vec k n)} (ker : L.ker ≤ U) :
    finrank k (U.map L)+finrank k L.ker = finrank k U := by
  let T := L.comp U.subtype
  have image : T.range = U.map L := by rw [show T = _ from rfl,LinearMap.range_comp,U.range_subtype]
  have kernel : T.ker = L.ker.comap U.subtype := by ext x; rfl
  have h := T.finrank_range_add_finrank_ker
  rw [image,kernel,(Submodule.comapSubtypeEquivOfLe ker).finrank_eq] at h
  exact h

omit [CharZero k] in
private theorem mem_quotientImage_iff {L : Vec k n →ₗ[k] Vec k m} {U : Submodule k (Vec k n)}
    (ker : L.ker ≤ U) (x : Vec k n) : L x ∈ U.map L ↔ x ∈ U := by
  constructor
  · rintro ⟨v,hv,e⟩
    have dx : x-v ∈ L.ker := LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])
    simpa only [sub_add_cancel] using U.add_mem (ker dx) hv
  · exact fun h ↦ ⟨x,h,rfl⟩

/-- A saturated flag descends to the quotient through an arbitrary
linear section. Its transverse normal and quadratic form are pulled
back on that section. The new radical is the radical of that form. -/
theorem normalFlag_onQuotient {F : Poly k n} {G : Poly k m} (L : Vec k n →ₗ[k] Vec k m)
    (sur : Function.Surjective L) (eq : F = linearPullback L G) {A S H : Submodule k (Vec k n)}
    {R : ℕ} (flag : normalFlag F A S H R) (inside : L.ker ≤ S) :
    ∃ A' R', normalFlag G A' (S.map L) (H.map L) R' := by
  classical
  obtain ⟨_,sub,hd,y,Q,_,sym,hyper,gradient,_,_⟩ := flag
  obtain ⟨J,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have split (x) : L (J x) = x := DFunLike.congr_fun inv x
  have mem (U : Submodule k (Vec k n)) (ker : L.ker ≤ U) (x) : J x ∈ U ↔ x ∈ U.map L :=
    (mem_quotientImage_iff ker (J x)).symm.trans (by rw [split])
  let M := J.toMatrix'
  let z := Mᵀ *ᵥ y
  let Q' := Mᵀ*(Q*M)
  let S' := S.map L
  let H' := H.map L
  let A' := restrictedMatrixRadical Q' S'
  have rad (x) : x ∈ A' ↔ x ∈ S' ∧ ∀ v ∈ S', dot v (Q' *ᵥ x) = 0 := mem_restrictedMatrixRadical ..
  have aS : A' ≤ S' := fun x hx ↦ ((rad x).mp hx).1
  have dotZ (x : Vec k m) : dot z x = dot y (J x) := by
    change (Mᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ J x
    rw [dotProduct_comm (Mᵀ *ᵥ y) x,Matrix.dotProduct_mulVec,vecMul_transpose,J.toMatrix'_mulVec,dotProduct_comm]
  have quadQ (x : Vec k m) : quad Q' x = quad Q (J x) := by
    change x ⬝ᵥ (Mᵀ*(Q*M)) *ᵥ x = _
    rw [← mulVec_mulVec,← mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose,J.toMatrix'_mulVec]; rfl
  have hyp (x) : x ∈ H' ↔ dot z x = 0 := by
    rw [dotZ,← mem H (inside.trans sub)]
    change J x ∈ (H : Set _) ↔ _; rw [hyper]; rfl
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have hdim := quotientImage_finrank (inside.trans sub)
  have dim : finrank k H'+1 = m := by dsimp [H']; omega
  have ne : z ≠ 0 := by
    intro zero
    have full : H' = ⊤ := top_unique fun x _ ↦ (hyp x).mpr (by simp [zero,dot])
    rw [full,finrank_top,finrank_fin_fun] at dim; omega
  have qSym : Q'.IsSymm := by simp [Q',Matrix.IsSymm,Matrix.transpose_mul,sym.eq,Matrix.mul_assoc]
  have form : G = linearPullback J F := MvPolynomial.funext fun x ↦ by rw [eq,eval_linearPullback,eval_linearPullback,split]
  refine ⟨A',finrank k S'-finrank k A',aS,Submodule.map_mono sub,dim,z,Q',ne,qSym,Set.ext hyp,?_,
    Set.ext rad,by change finrank k A'+(finrank k S'-finrank k A')=finrank k S'; have := Submodule.finrank_mono aS; omega⟩
  intro x hx i
  change gradientAt G x i = _
  rw [form,gradientAt_linearPullback,quadQ]
  have gh (j) : gradientAt F (J x) j = quad Q (J x)*y j := gradient _ ((mem S inside x).mpr hx) j
  simp only [gh,z,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ by dsimp [M]; ring)

omit [CharZero k] in
/-- The covector kernel and its order-three Jacobian descend along the
same quotient. The rank of the kernel drops by the full vertex dimension. -/
theorem polarTest_onQuotient {F : Poly k n} {G : Poly k m} (hom : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k m) (eq : F = linearPullback L G) {A S H : Submodule k (Vec k n)}
    (sub : S ≤ H) (inside : L.ker ≤ S) (test : polarTest F A S H)
    (A' : Submodule k (Vec k m)) (aS : A' ≤ S.map L) : polarTest G A' (S.map L) (H.map L) := by
  rintro _ ⟨v,vH,rfl⟩ vOut
  obtain ⟨w,wH,D,hD,dim,t,outT,u,onD,nd,_⟩ := test v vH (fun h ↦ vOut ⟨_,h,rfl⟩)
  let P := polar (polar G (L v)) (L w)
  have value (x) : eval x (polar (polar F v) w) = eval (L x) P := by
    rw [eq,polar_linearPullback,polar_linearPullback,eval_linearPullback]
  have desc (x) : x ∈ D ↔ x ∈ S ∧ eval (L x) P = 0 := by
    rw [← value,← SetLike.mem_coe,hD]; rfl
  have linear : P.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]; exact (show (pderiv i (polar G (L v))).IsHomogeneous 1 from (cubicPolar_homogeneous hom _).pderiv).C_mul _
  have atZero : eval 0 P = 0 := by rw [eval_zero]; exact linear.coeff_eq_zero (d := 0) (by simp)
  have kerD : L.ker ≤ D := fun x hx ↦ (desc x).mpr ⟨inside hx,by rw [LinearMap.mem_ker.mp hx,atZero]⟩
  have dimD := quotientImage_finrank kerD
  have dimS := quotientImage_finrank inside
  refine ⟨L w,⟨_,wH,rfl⟩,D.map L,?_,by omega,L t,fun h ↦ outT ((mem_quotientImage_iff (inside.trans sub) t).mp h),
    L ∘ u,fun i ↦ ⟨_,onD i,rfl⟩,?_,aS⟩
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have mem := (desc z).mp hz
      exact ⟨⟨_,mem.1,rfl⟩,mem.2⟩
    · rintro ⟨⟨z,hz,rfl⟩,zero⟩
      exact ⟨_,(desc _).mpr ⟨hz,zero⟩,rfl⟩
  · rw [restrictedPolarJacobian] at nd ⊢
    have ident (i j) : cubicMixedPolar F t (u i) (u j) = cubicMixedPolar G (L t) (L (u i)) (L (u j)) := by
      simp only [eq,cubicMixedPolar,polar_linearPullback,eval_linearPullback,map_zero]
    simpa only [ident,Function.comp_apply] using nd

/-- Apply the geometric polar test directly to a flag of the original
n-variable cubic. Both the images of its spaces and the test covectors
are obtained on the essential quotient selected by the arithmetic frame. -/
theorem fiveSpacePolar_originalCount (rect : Claim.eightWeightAlternatives) (frames : Claim.quotientMonomials)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ c > (1:ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (c*B) ∧
      ∃ (A S H : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), normalFlag (geometric F) A S H R ∧
        finrank (Alg K) S+3=n ∧ polarTest (geometric F) A S H) := by
  classical
  obtain ⟨c,hc,make⟩ := frames K n 8
  refine ⟨c,hc,(fiveSpacePolarTest_count rect K n c hn hc.le).monoFamily ?_⟩
  rintro F B geo ⟨rank,cod,low,free,A,S,H,R,flag,dimS,test⟩
  have normal : ¬singularCodim F 1 := by
    rintro ⟨j,hj,cj⟩
    obtain ⟨s,hs,cs⟩ := cod
    have e : j=s := by exact_mod_cast hj.symm.trans hs
    omega
  obtain ⟨G,w,frame⟩ := make F geo rank
  have ⟨L,sur,vals,_⟩ := frame
  let ι := algebraMap K (Alg K)
  let P := (L.toMatrix'.map ι).mulVecLin
  have surM : Function.Surjective L.toMatrix'.mulVec := by
    intro y
    obtain ⟨x,hx⟩ := sur y
    exact ⟨x,(L.toMatrix'_mulVec x).trans hx⟩
  have onto : Function.Surjective P := by
    obtain ⟨J,inv⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp surM
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    exact ⟨J.map ι,by rw [← Matrix.map_mul,inv,Matrix.map_one _ ι.map_zero ι.map_one]⟩
  have original : F = linearPullback L G := MvPolynomial.funext fun x ↦ (vals x).trans (eval_linearPullback ..).symm
  have eq : geometric F = linearPullback P (geometric G) := original ▸ linearPullback_baseChange ι L G
  have strict : S < H := Submodule.lt_of_le_of_finrank_lt_finrank flag.2.1 (by have := flag.2.2.1; omega)
  have inside := polarTest_quotientKernel (geo.1.map ι) P eq flag test strict
  obtain ⟨A',R',flag'⟩ := normalFlag_onQuotient P onto eq flag inside
  have hdim : finrank (Alg K) (S.map P)+finrank (Alg K) P.ker = finrank (Alg K) S :=
    quotientImage_finrank inside
  have rankP : 8+finrank (Alg K) P.ker = n := by
    have rankSum := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rankSum
    exact rankSum
  have hom := ((surjectiveQuotient_geoForm L sur geo vals).1).map ι
  have five : finrank (Alg K) (S.map P) = 5 := by
    apply Nat.add_right_cancel (m := finrank (Alg K) P.ker+3)
    calc
      _ = (finrank (Alg K) (S.map P)+finrank (Alg K) P.ker)+3 := by omega
      _ = n := (congrArg (·+3) hdim).trans dimS
      _ = 8+finrank (Alg K) P.ker := rankP.symm
      _ = _ := by omega
  exact ⟨rank,normal,low,free,G,w,frame,A',S.map P,H.map P,R',flag',five,
    polarTest_onQuotient hom P eq flag.2.1 inside test A' flag'.1⟩

end DimensionGrowth
