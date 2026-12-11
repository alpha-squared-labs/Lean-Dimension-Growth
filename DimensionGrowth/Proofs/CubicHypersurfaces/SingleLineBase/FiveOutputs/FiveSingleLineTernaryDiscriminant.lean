/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenTernary
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Two original-field linear equations cut out every lower-rank
quadratic in the last three directions of the eleven-coordinate frame. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

private def ternaryMember (v : Vec k 4) : Poly k 3 :=
  C (v 0)*X 0^2+C (v 1)*(X 0*X 1)+C (v 2)*(X 0*X 2)+C (v 3)*X 1^2

private theorem ternaryMember_rank (v : Vec k 4) : effective (ternaryMember v)≤2 ↔ v 2=0 ∨ v 3=0 := by
  let M : Mat k 3 := !![2*v 0,v 1,v 2;v 1,2*v 3,0;v 2,0,0]
  have mat : quadricHessian k 3 (ternaryMember v)=M := by
    ext i j
    change eval 0 (pderiv j (pderiv i (ternaryMember v)))=_
    fin_cases i <;> fin_cases j <;> simp [ternaryMember,M,pderiv_X,map_ofNat] <;> ring
  have det : M.det= -(2*v 3*(v 2)^2) := by simp [M,det_fin_three];ring
  have hom : (ternaryMember v).IsHomogeneous 2 := by
    have one := isHomogeneous_X k (0:Fin 3)
    have two := isHomogeneous_X k (1:Fin 3)
    have three := isHomogeneous_X k (2:Fin 3)
    simpa only [ternaryMember,pow_two] using ((((one.mul one).C_mul (v 0)).add ((one.mul two).C_mul (v 1))).add
      ((one.mul three).C_mul (v 2))).add ((two.mul two).C_mul (v 3))
  rw [←quadricHessian_rank_effective hom,mat]
  have singular : M.rank≤2 ↔ M.det=0 := by
    constructor
    · intro low
      by_contra nz
      have full := rank_of_det_ne_zero nz
      norm_num at full
      omega
    intro nd
    have ns : M.rank≠3 := fun full ↦ ((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr full))).ne_zero nd
    have hi : M.rank≤3 := M.rank_le_card_width.trans (Fintype.card_fin _).le
    omega
  rw [singular,det]
  simp [or_comm]

private def ternaryCoordinates (k : Type) [Field k] (σ : Equiv.Perm (Fin 9)) : Vec k 9 →ₗ[k] Vec k 3 :=
  LinearMap.pi fun i ↦ LinearMap.proj (σ (i.castAdd 6))

private def ternaryProbe (σ : Equiv.Perm (Fin 9)) (y : Vec k 3) : Vec k 9 :=
  Fin.append y (0 : Vec k 6) ∘ σ.symm

omit [CharZero k] in
private theorem ternaryProbe_coordinates (σ : Equiv.Perm (Fin 9)) (y : Vec k 3) :
    ternaryCoordinates k σ (ternaryProbe σ y)=y := by
  funext i;simp [ternaryCoordinates,ternaryProbe]

omit [CharZero k] in
private theorem ternaryRepresentation (σ : Equiv.Perm (Fin 9)) {Q : Poly k 9} (mem : Q∈elevenThreeHeavySpan k σ) :
    ∃ v : Vec k 4,∀ x,eval x Q=eval (ternaryCoordinates k σ x) (ternaryMember v) := by
  change Q∈Submodule.span k (Set.range (fun i ↦ monomial (elevenThreeHeavyTerms σ i) (1:k))) at mem
  rw [←Fintype.range_linearCombination] at mem
  obtain ⟨v,rfl⟩ := mem
  refine ⟨v,fun x ↦ ?_⟩
  have mono (i j : Fin 9) : monomial (quadraticMonomialIndex i j) (1:k)=(X i : Poly k 9)*X j := by
    rw [X,X,monomial_mul_monomial,one_mul]
  rw [Fintype.linearCombination_apply,Fin.sum_univ_four]
  simp only [smul_eq_C_mul,map_add,map_mul,eval_C]
  change v 0*eval x (monomial (quadraticMonomialIndex (σ 0) (σ 0)) 1)+
    v 1*eval x (monomial (quadraticMonomialIndex (σ 0) (σ 1)) 1)+
    v 2*eval x (monomial (quadraticMonomialIndex (σ 0) (σ 2)) 1)+
    v 3*eval x (monomial (quadraticMonomialIndex (σ 1) (σ 1)) 1)=_
  simp only [mono,map_mul,eval_X,ternaryMember,map_add,map_pow,eval_C]
  change v 0*(x (σ 0)*x (σ 0))+v 1*(x (σ 0)*x (σ 1))+v 2*(x (σ 0)*x (σ 2))+v 3*(x (σ 1)*x (σ 1))=
    v 0*x (σ 0)^2+v 1*(x (σ 0)*x (σ 1))+v 2*(x (σ 0)*x (σ 2))+v 3*x (σ 1)^2
  ring

/-- The two linear equations are defined by evaluations over k. One is
the mixed coefficient x₀x₂ and the other the square coefficient x₁².
Their kernels may contain the entire parameter space. -/
theorem elevenThreeHeavy_lowRankUnion {V : Type*} [AddCommGroup V] [Module k V]
    (σ : Equiv.Perm (Fin 9)) (Q : V →ₗ[k] Poly k 9) (mem : ∀ h,Q h∈elevenThreeHeavySpan k σ) :
    ∃ c d : Module.Dual k V,∀ h,effective (Q h)≤2 ↔ h∈c.ker ∨ h∈d.ker := by
  let ev (v : Vec k 3) := (aeval (R:=k) (ternaryProbe σ v)).toLinearMap.comp Q
  let c := ev ![1,0,1] - ev ![1,0,0]
  let d := ev ![0,1,0]
  refine ⟨c,d,fun h ↦ ?_⟩
  obtain ⟨v,fit⟩ := ternaryRepresentation σ (mem h)
  have eq := surjectiveQuotient_effective (ternaryCoordinates k σ) (fun y ↦ ⟨_,ternaryProbe_coordinates σ y⟩) fit
  rw [eq,ternaryMember_rank]
  have val (y : Vec k 3) : ev y h=eval y (ternaryMember v) := by
    change eval (ternaryProbe σ y) (Q h)=_
    rw [fit,ternaryProbe_coordinates]
  have mixed : c h=v 2 := by
    change ev ![1,0,1] h-ev ![1,0,0] h=v 2
    simp [val,ternaryMember]
  have square : d h=v 3 := by
    change ev ![0,1,0] h=v 3;simp [val,ternaryMember]
  change v 2=0 ∨ v 3=0 ↔ c h=0 ∨ d h=0
  rw [mixed,square]

/-- The same union describes the Hessian ranks of the original cubic
at every vector of the actual kernel of the six lightest arithmetic rows. -/
theorem elevenThreeHeavy_originalLowRankUnion {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {G : Poly K 9} (w : Vec ℝ 9) (L : Vec K n →ₗ[K] Vec K 9)
    (sur : Function.Surjective L) (hom : F.IsHomogeneous 3) (values : ∀ x,eval x F=eval (L x) G)
    (mask : Submodule.span K (Set.range (fun i : Fin 3 ↦ pderiv (Tuple.sort w (Fin.natAdd 6 i)) G))≤
      elevenThreeHeavySpan K (Tuple.sort w)) :
    let S := (sortedRows L w 6 (by decide)).ker
    ∃ c d : Module.Dual K S,∀ h : S,(hessian F h.val).rank≤2 ↔ h∈c.ker ∨ h∈d.ker := by
  intro S
  let σ := Tuple.sort w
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
    have eq : Fin.natAdd 6 a=σ.symm j := Fin.ext (by change 6+((σ.symm j).val-6)=(σ.symm j).val; omega)
    apply Submodule.smul_mem
    apply mask
    apply Submodule.subset_span
    exact ⟨a,by change pderiv (σ (Fin.natAdd 6 a)) G=pderiv j G;rw [eq,σ.apply_symm_apply]⟩
  obtain ⟨c,d,rank⟩ := elevenThreeHeavy_lowRankUnion σ Q mem
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  refine ⟨c,d,fun h ↦ ?_⟩
  have val (x) : eval x (polar F h.val)=eval (L x) (Q h) := by
    rw [eq,polar_linearPullback,eval_linearPullback];rfl
  have rk := surjectiveQuotient_effective L sur val
  rw [←cubicHessianMap_apply hom]
  change (quadricHessian K n (polar F h.val)).rank≤2 ↔ _
  rw [quadricHessian_rank_effective (cubicPolar_homogeneous hom h.val),rk]
  exact rank h

end DimensionGrowth
