/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianKernelDirection
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! A kernel lift of the fixed normal direction annihilates the original
radical. Its Hessian on the quadric span has rank at most one, since the
span, the lift and the centre annihilate the image. An isotropic point
on the remaining binary subspace gives the maximal linear component. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
  {A S H : Submodule k (Vec k n)}

private theorem rankThree_sharedKernel [IsAlgClosed k] (hom : F.IsHomogeneous 3) (essential : effective F=8)
    (flag : normalFlag F A S H 3) (width : finrank k S+3=n) (maximal : ∀ z, (hessian F z).rank ≤ 7) :
    ∃ x ∉ H, ∃ v ∈ H, v ∉ S ∧ (hessian F x) *ᵥ v=0 ∧ v ∈ singularCone F ∧
      A ≤ (hessian F v).mulVecLin.ker := by
  obtain ⟨u,hu,nu,common⟩ := rankThree_commonNormalDirection hom essential flag width maximal
  obtain ⟨_,_,_,_,_,_,_,rank⟩ := flag.2.2.2
  obtain ⟨x,out,active,low⟩ := normalFlag_twoActiveHessian hom flag (by omega)
  have seven : (hessian F x).rank=7 := (maximal _).antisymm low
  obtain ⟨v,kv,nv⟩ := Set.not_subset.mp (rankThree_activeKernel_not_le hom flag width out active seven)
  let W := coordinateAnnihilator (A.map (hessian F x).mulVecLin)
  have entry (t a : Vec k n) : t ⬝ᵥ hessian F x *ᵥ a = x ⬝ᵥ hessian F a *ᵥ t := by
    rw [cubicHessian_triple_swap hom,cubicHessian_mul_swap hom t a]
  have inW (t : Vec k n) (van : ∀ a ∈ A, hessian F a *ᵥ t=0) : t ∈ W := by
    apply (mem_coordinateAnnihilator _ t).mpr
    rintro _ ⟨a,ha,rfl⟩
    change t ⬝ᵥ hessian F x *ᵥ a=0
    rw [entry,van a ha,dotProduct_zero]
  have cover : S ⊔ k ∙ u = W := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le (fun t ht ↦ inW t fun a ha ↦ normalFlag_radicalHessian hom flag ha t ht)
      ((Submodule.span_singleton_le_iff_mem ..).mpr (inW u common)))
    rw [Submodule.finrank_sup_span_singleton nu]
    have size : finrank k (A.map (hessian F x).mulVecLin)+finrank k W=n := coordinateAnnihilator_rank _
    omega
  have vw : v ∈ W := by
    apply (mem_coordinateAnnihilator _ v).mpr
    rintro _ ⟨a,ha,rfl⟩
    change v ⬝ᵥ hessian F x *ᵥ a = 0
    rw [(hessian_isSymm F x).dotProduct_mulVec_comm,show hessian F x *ᵥ v=0 from kv,dotProduct_zero]
  refine ⟨x,out,v,rankThree_activeKernel_le_hyperplane hom flag width out active maximal kv,nv,kv,
    maximalHessian_kernelSingular hom x (fun z ↦ seven ▸ maximal z) kv,?_⟩
  intro a ha
  change hessian F v *ᵥ a=0
  rw [cubicHessian_mul_swap hom]
  have contain : S ⊔ k ∙ u ≤ (hessian F a).mulVecLin.ker := sup_le (normalFlag_radicalHessian hom flag ha)
    ((Submodule.span_singleton_le_iff_mem ..).mpr (common a ha))
  exact contain (cover.symm ▸ vw)

private theorem residualIsotropic [IsAlgClosed k] (Q : Mat k n) (U : Submodule k (Vec k n))
    (size : finrank k A+2 ≤ finrank k U) : ∃ z ∈ U, z ∉ A ∧ quad Q z=0 := by
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp (show ¬U ≤ A from fun h ↦ by have := Submodule.finrank_mono h; omega)
  let T := A ⊔ k ∙ p
  have tr : finrank k T = finrank k A+1 := Submodule.finrank_sup_span_singleton np
  obtain ⟨q,hq,nq⟩ := Set.not_subset.mp (show ¬U ≤ T from fun h ↦ by have := Submodule.finrank_mono h; omega)
  by_cases iso : quad Q q=0
  · exact ⟨q,hq,fun h ↦ nq ((le_sup_left : A ≤ T) h),iso⟩
  let a := quad Q q
  let b := p ⬝ᵥ Q *ᵥ q + q ⬝ᵥ Q *ᵥ p
  let c := quad Q p
  obtain ⟨d,root⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (by decide : 0 < 2)
  let t := (d-b)/(2*a)
  have equation : c+b*t+a*t^2=0 := by
    dsimp only [t]
    field_simp [show a ≠ 0 from iso]
    linear_combination root
  refine ⟨p+t • q,U.add_mem hp (U.smul_mem t hq),?_,?_⟩
  · intro mem
    by_cases zero : t=0
    · exact np (by simpa [zero] using mem)
    have vec : t • q ∈ T := by
      rw [show t • q=(p+t • q)-p by abel]
      exact T.sub_mem ((le_sup_left : A ≤ T) mem) ((le_sup_right : k ∙ p ≤ T) (Submodule.mem_span_singleton_self p))
    exact nq ((T.smul_mem_iff zero).mp vec)
  · change (p+t • q) ⬝ᵥ Q *ᵥ (p+t • q)=0
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,smul_eq_mul]
    change (p ⬝ᵥ Q *ᵥ p + _ + _) = 0
    change p ⬝ᵥ Q *ᵥ p + (p ⬝ᵥ Q *ᵥ q + q ⬝ᵥ Q *ᵥ p)*t + (q ⬝ᵥ Q *ᵥ q)*t^2 = 0 at equation
    linear_combination equation

private theorem singularSpace_add_vector (hom : F.IsHomogeneous 3) (U : Submodule k (Vec k n))
    (sing : (U : Set _) ⊆ singularCone F) {v : Vec k n} (sv : v ∈ singularCone F)
    (orth : U ≤ (hessian F v).mulVecLin.ker) : ((U ⊔ k ∙ v : Submodule k (Vec k n)) : Set _) ⊆ singularCone F := by
  intro t ht
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp ht
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  apply (cubicHessian_self_zero_iff hom _).mp
  have sum : hessian F (z+c • v)=hessian F z+c • hessian F v := by simp only [← cubicHessianMap_apply hom,map_add,map_smul]
  rw [sum,Matrix.add_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.smul_mulVec,Matrix.mulVec_add,
    Matrix.mulVec_smul,(cubicHessian_self_zero_iff hom z).mpr (sing hz),(cubicHessian_self_zero_iff hom v).mpr sv,
    cubicHessian_mul_swap hom z v,show hessian F v *ᵥ z=0 from orth hz]
  simp

/-- In the original n coordinates, two active radical polars and a
global rank-seven cap force a linear subspace of codimension four in
the singular cone. The original vertex may have any dimension. -/
theorem rankThreeHessian_singularSpace [IsAlgClosed k] (hom : F.IsHomogeneous 3) (essential : effective F=8)
    (flag : normalFlag F A S H 3) (width : finrank k S+3=n) (maximal : ∀ z, (hessian F z).rank ≤ 7) :
    ∃ L : Submodule k (Vec k n), finrank k L+4=n ∧ (L : Set _) ⊆ singularCone F := by
  obtain ⟨x,ox,v,hv,nv,kv,sv,radical⟩ := rankThree_sharedKernel hom essential flag width maximal
  obtain ⟨y,Q,_,sym,hyper,grad,rad,rank⟩ := flag.2.2.2
  let T := (S ⊔ k ∙ v) ⊔ k ∙ x
  let M := (hessian F v).mulVecLin
  let U := S ⊓ M.ker
  have inH : S ⊔ k ∙ v ≤ H := sup_le flag.2.1 ((Submodule.span_singleton_le_iff_mem ..).mpr hv)
  have tr : finrank k T = finrank k S+2 := by
    rw [show finrank k T = _ from Submodule.finrank_sup_span_singleton (show x ∉ S ⊔ k ∙ v from fun h ↦ ox (inH h)),
      Submodule.finrank_sup_span_singleton nv]
  have image : S.map M ≤ coordinateAnnihilator T := by
    rintro _ ⟨s,hs,rfl⟩
    apply (mem_coordinateAnnihilator T _).mpr
    let f := dotProductEquiv k (Fin n) (M s)
    have vanish : T ≤ f.ker := by
      refine sup_le (sup_le (fun p hp ↦ ?_) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_))
        ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
      · change (hessian F v *ᵥ s) ⬝ᵥ p = 0
        rw [dotProduct_comm,cubicHessian_triple_swap hom,normalGradient_hessianPair hom sym grad hp hs,
          dotProduct_smul,smul_eq_mul,show v ⬝ᵥ y=0 from (dotProduct_comm _ _).trans ((Set.ext_iff.mp hyper v).mp hv),mul_zero]
      · change (hessian F v *ᵥ s) ⬝ᵥ v=0
        rw [dotProduct_comm,(hessian_isSymm F v).dotProduct_mulVec_comm,(cubicHessian_self_zero_iff hom v).mpr sv,dotProduct_zero]
      · change (hessian F v *ᵥ s) ⬝ᵥ x=0
        rw [dotProduct_comm,(hessian_isSymm F v).dotProduct_mulVec_comm,cubicHessian_mul_swap hom v x,kv,dotProduct_zero]
    exact fun z hz ↦ vanish hz
  have img := Submodule.finrank_mono image
  have dim : finrank k T + finrank k (coordinateAnnihilator T) = n := coordinateAnnihilator_rank T
  have annRank : finrank k (coordinateAnnihilator T) = 1 := by rw [tr] at dim; omega
  rw [annRank] at img
  have nullity : finrank k (S.map M)+finrank k U=finrank k S := subspace_map_nullity M S
  obtain ⟨z,hz,nz,iso⟩ := residualIsotropic (A:=A) Q U (by omega)
  let B := A ⊔ k ∙ z
  have within : B ≤ S := sup_le flag.1 ((Submodule.span_singleton_le_iff_mem ..).mpr hz.1)
  have bound : finrank k B=finrank k A+1 := Submodule.finrank_sup_span_singleton nz
  refine ⟨B ⊔ k ∙ v,?_,?_⟩
  · rw [Submodule.finrank_sup_span_singleton (show v ∉ B from fun p ↦ nv (within p)),bound]
    omega
  · have inside : (A : Set _) ⊆ singularCone F := by
      intro a ha
      apply (cubicHessian_self_zero_iff hom a).mp
      exact normalFlag_radicalHessian hom flag ha a (flag.1 ha)
    have sz : z ∈ singularCone F := by
      apply (cubicHessian_self_zero_iff hom z).mp
      rw [normalGradient_hessianPair hom sym grad hz.1 hz.1,show z ⬝ᵥ Q *ᵥ z=0 from iso,mul_zero,zero_smul]
    have orth : A ≤ (hessian F z).mulVecLin.ker := fun a ha ↦
      (cubicHessian_mul_swap hom z a).trans (normalFlag_radicalHessian hom flag ha z hz.1)
    exact singularSpace_add_vector hom B (singularSpace_add_vector hom A inside sz orth) sv
      (sup_le radical ((Submodule.span_singleton_le_iff_mem ..).mpr hz.2))

/-- The entire transverse-rank-three geometric alternative in `Claim.eightVariableHessian`,
with the dimension of the singular cone taken in the original ambient
space over the algebraic closure. -/
theorem rankThreeHessian_alternative {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (hom : F.IsHomogeneous 3) (essential : effective F=8) (cod : singularCodim F 3)
    {A S H : Submodule (Alg K) (Vec (Alg K) n)} (flag : normalFlag (geometric F) A S H 3)
    (width : finrank (Alg K) S+3=n) : spanCase F 4 ∨ ∃ x, 8 ≤ (hessian (geometric F) x).rank := by
  by_contra! neg
  have eight : effective (geometric F)=8 := (effective_baseChange F).trans essential
  have maximum (z) : (hessian (geometric F) z).rank ≤ 7 := Nat.le_of_lt_succ (neg.2 z)
  obtain ⟨L,dim,van⟩ := rankThreeHessian_singularSpace (F:=geometric F) (hom.map _) eight flag width maximum
  obtain ⟨d,sd,cd⟩ := cod
  have eq : finrank (Alg K) L=d := by omega
  have n8 := (vertex_kernel_rank F).2
  have prime := (subspaceIdeal_dimension L (d:=d-1) (by omega)).1.2.1
  apply neg.1
  have closed : closedCone (L : Set (Vec (Alg K) n)) := ⟨subspace_zeroLocus L,fun c u hu ↦ L.smul_mem c hu⟩
  refine ⟨(L : Set (Vec (Alg K) n)),⟨closed,prime,van,?_⟩,?_⟩
  · rw [subspace_affineDim,sd,eq]
  · rw [Submodule.span_eq]
    exact dim

/-- The eight-variable Hessian alternative from the geometric input for a single nonsingular
binary output at transverse rank four. -/
theorem eightVariableHessian_of_rankFourAlternative (input : Claim.hessianFlagHeight)
    (four : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → ∀ (F : Poly K n),
      effective F=8 → geoForm 3 F → singularCodim F 3 →
      ∀ (A S H : Submodule (Alg K) (Vec (Alg K) n)), normalFlag (geometric F) A S H 4 →
      finrank (Alg K) S+3=n → (∃ E, oneBinaryOutput (geometric F) E S H) →
      ¬polarTest (geometric F) A S H → spanCase F 4 ∨ ∃ x, 8 ≤ (hessian (geometric F) x).rank) :
    Claim.eightVariableHessian := by
  apply eightVariableHessian_of_rankAlternative input
  intro K inst nf n hn F eff geo cod A S H R flag width model
  rcases model with rfl | ⟨rfl,output,test⟩
  · exact rankThreeHessian_alternative geo.1 eff cod flag width
  · exact four K n hn F eff geo cod A S H flag width output test

end DimensionGrowth
