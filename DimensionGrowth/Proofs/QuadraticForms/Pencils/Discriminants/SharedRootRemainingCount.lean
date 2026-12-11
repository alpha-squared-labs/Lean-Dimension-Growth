/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootOutputReduction
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubeBudget
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootPairBudget
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootPairCutoff
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootOriginalFlag
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootSecondFlag
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootRadicalPolarTest
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairTransverseRanks
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.GeometricPlaneHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The last common-root branch of `Claim.eightVariableQuadricSpan`. The fiber of the original
pair of binary coordinates either carries a nonzero cube or has two
intrinsic singular planes. The small rational radical may be the
radical of the second plane. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The reduced common-root family is covered by the original polar
estimate on one of the two flags. Its height thresholds are chosen
before the cubic, height or flags, over each arbitrary number field. -/
theorem eightVariableQuadricSpan_of_splitPolarHeight
    (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds) (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (polarBound : Claim.eightVariablePolarTest) (hessian : Claim.eightVariableHessian)
    (linear : Claim.maximalLinearComponent) (sectionCount : Claim.invariantVertexSmallHeight)
    (boxes : Claim.boxesAndGrid) (pair : Claim.conjugateRadicalPair)
    (splitHeight : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ c ≥ (1:ℝ),
      ∀ (F : Poly K n) (H : Submodule K (Vec K n)) (T S S' : Submodule (Alg K) (Vec (Alg K) n))
        (w z m : Vec (Alg K) n →ₗ[Alg K] Alg K), F.IsHomogeneous 3 → finrank K H+1=n →
        baseSpace H ⊓ w.ker=T → T ⊓ z.ker=S → T ⊓ m.ker=S' →
        (∃ d∈baseSpace H, w d≠0) → (∃ x∈T, z x≠0) → (∃ x∈T, m x≠0) →
        (∀ d∈baseSpace H, ∀ x∈T, eval x (polar (geometric F) d)=w d*(z x*m x)) →
        geometricPlaneHeight K S*geometricPlaneHeight K S' ≤ c*coeffHeight F*planeHeight H*geometricPlaneHeight K T) :
    Claim.eightVariableQuadricSpan := by
  apply eightVariableQuadricSpan_of_sharedRoot six seven ind strong flags polarBound hessian linear sectionCount boxes pair
  intro K _ _ n hn
  obtain ⟨r,hr,split⟩ := splitHeight K n
  obtain ⟨b,hb,vanishes⟩ := sharedRootCube_vanishesAfterCutoff K n hn
  obtain ⟨c,_,largePair⟩ := sharedRootPair_largeRadicals K n hn r hr
  let a := max b c
  have ba : b≤a := le_max_left ..
  have ca : c≤a := le_max_right ..
  have ha : 1≤a := hb.trans ba
  obtain ⟨M,hM,polar⟩ := polarBound K n 1 hn le_rfl
  refine ⟨a,ha,M,hM,?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := polar η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,cod,quad,low,free,nonlinear,noPair,H,A,S,R,flag,size,ranks,out,failed,noRad,noVertex⟩
  apply count F geo B big
  refine ⟨eff,quad,cod,low,free,?_⟩
  have bo : 1≤B := by linarith
  have gf : (geometric F).IsHomogeneous 3 := geo.1.map _
  have width : finrank (Alg K) S+2=finrank (Alg K) (baseSpace H) := by have := flag.2.2.1; omega
  obtain ⟨eS,eDim⟩ := sharedRootBinaryOutput_vertex gf flag width out
  obtain ⟨L,V,onto,ontoV,kL,kV,formula⟩ := sharedRootBinaryOutput_coordinates gf out
  let w := (LinearMap.proj (R:=Alg K) (φ:=fun _ : Fin 2 ↦ Alg K) 1).comp L
  let z := (LinearMap.proj (R:=Alg K) (φ:=fun _ : Fin 2 ↦ Alg K) 0).comp L
  let T := baseSpace H ⊓ w.ker
  have kerZ : T ⊓ z.ker=S := binaryCoordinatePlane_kernel (baseSpace H) S flag.2.1 L kL
  have sub : S≤T := kerZ ▸ inf_le_left
  have tensor : sharedRootTensorFlag (geometric F) (sectionVertexSpace (geometric F) (baseSpace H)) S T (baseSpace H) :=
    sharedRootTensorFlag_of_coordinates gf flag eS L V onto ontoV kL kV formula
  have zero := vanishes a B F A S T H R ba geo bo low flag size ranks tensor noRad noVertex
  obtain ⟨m,S',A',R',cut,restrict,deriv,ne,dim,sum,intrinsic,second⟩ :=
    sharedRootCoordinates_secondFlag gf flag L V onto ontoV kL formula (fun x hx ↦ zero x.val ⟨x.property,hx⟩)
  have size' : finrank (Alg K) S'+3=n := dim ▸ size
  rcases normalFlag_secondPlane_ranks (by omega) geo.1 cod second size' (dim ▸ eDim.le) with component|⟨five,test⟩|ranks'
  · exact (nonlinear component).elim
  · exact ⟨A',S',baseSpace H,R',second,size',by omega,Or.inl test⟩
  by_cases short : geometricPlaneHeight K A≤B^2 ∨ geometricPlaneHeight K A'≤B^2
  · have inside : A≤S ⊓ S' := by
      rw [cut]
      exact sharedRootCoordinates_failedTest_radicalIntersection gf flag (by omega) L V onto kL formula m restrict T sub failed
    have presentation : commonRootSingularPair (geometric F) S S' (baseSpace H) :=
      ⟨⟨L,V,onto,ontoV,kL,formula,fun x hx ↦ zero x.val ⟨x.property,hx⟩⟩,intrinsic⟩
    have descent := sectionSingularPair_radicalAlternatives geo.1 H A S A' S' flag second (by simpa using ranks)
      size ne dim presentation inside
    rcases sectionSingularPair_smallRadical B flag second size size' ranks ranks' descent short with first|other|⟨P,small⟩
    · exact ⟨A,S,baseSpace H,R,flag,size,by omega,Or.inr (by simpa only [one_mul] using first)⟩
    · exact ⟨A',S',baseSpace H,R',second,size',by omega,Or.inr (by simpa only [one_mul] using other)⟩
    · exact (noPair ⟨P,small.trans (le_mul_of_one_le_left (sq_nonneg _) ha)⟩).elim
  obtain ⟨p,hp⟩ := onto ![0,1]
  obtain ⟨t,ht⟩ := onto ![1,0]
  obtain ⟨s,hs⟩ := ontoV ![1,0]
  have mixed : m s.val≠0 := (restrict s).trans_ne ((congrFun hs 0).trans_ne one_ne_zero)
  have prod := split F H T S S' w z m geo.1 (by simpa only [baseSpace_finrank] using flag.2.2.1)
    rfl kerZ cut.symm ⟨p.val,p.property,(congrFun hp 1).trans_ne one_ne_zero⟩
    ⟨t.val,⟨t.property,congrFun ht 1⟩,(congrFun ht 0).trans_ne one_ne_zero⟩ ⟨s.val,sub s.property,mixed⟩
    (fun d hd x hx ↦ deriv x hx d hd)
  rw [←geometricPlaneHeight_baseSpace H] at prod
  obtain ⟨vd,_,bound⟩ := largePair F B A S A' S' T H R R' geo bo low flag second size ranks ranks' tensor
    (le_of_not_ge (fun h ↦ short (Or.inl h))) (le_of_not_ge (fun h ↦ short (Or.inr h))) prod
  exact (noVertex ⟨by omega,bound.trans (mul_le_mul_of_nonneg_right ca (Real.rpow_nonneg (zero_le_one.trans bo) _))⟩).elim

end DimensionGrowth
