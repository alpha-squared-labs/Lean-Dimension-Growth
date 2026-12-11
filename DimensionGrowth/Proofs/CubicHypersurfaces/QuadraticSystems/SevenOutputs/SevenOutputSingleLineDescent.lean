/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugateNormalLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveRationalFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineSplitNonopposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSharpBox
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRationalFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! For the full seven-dimensional system of quadrics through a line,
the free plane of the cubic is fixed by every ground-field automorphism. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- A base point outside the translation space supplies one additional
independent quadratic, invariant along that space. -/
private theorem variationDimension_of_outsideBasePoint {k : Type} [Field k] [Infinite k]
    {f : ℕ} (M : NormalForms k 4 f) (Z : Submodule k (Vec k 4)) (J : Submodule k (Vec k f))
    (variation : ∀ z∈Z, ∀ x, M.mapValue (x+z)-M.mapValue x∈J)
    {y : Vec k 4} (outside : y∉Z) (base : M.mapValue y=0) :
    f+1 ≤ finrank k J+(4-finrank k Z).multichoose 2 := by
  obtain ⟨l,nonzero,ker⟩ := Z.exists_dual_map_eq_bot_of_notMem outside inferInstance
  let Q := (functionalPolynomial l)^2
  let V := (aeval (R:=k) y).toLinearMap
  have span : Submodule.span k (Set.range M.outputs) ≤ V.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun base i
  have nz : Q ∉ Submodule.span k (Set.range M.outputs) := by
    intro inside
    have zero : eval y Q=0 := span inside
    exact (pow_ne_zero 2 nonzero) (by simpa only [Q,map_pow,eval_functionalPolynomial] using zero)
  let N : NormalForms k 4 (f+1) := {
    outputs := Fin.cons Q M.outputs
    quadratic := fun i ↦ Fin.cases (by change (functionalPolynomial l ^ 2).IsHomogeneous 2; simpa only [Nat.mul_one,Nat.one_mul] using (functionalPolynomial_hom l).pow 2)
      M.quadratic i
    independent := linearIndependent_finCons.mpr ⟨M.independent,nz⟩
    residual := M.residual
    cubic := M.cubic }
  let I : Vec k f →ₗ[k] Vec k (f+1) := LinearMap.pi (Fin.cons 0 (fun j : Fin f ↦ LinearMap.proj j))
  have diff (z) (hz : z∈Z) (x) : N.mapValue (x+z)-N.mapValue x ∈ J.map I := by
    refine ⟨_,variation z hz x,funext fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      have van : l z=0 := (Submodule.map_le_iff_le_comap.mp ker.le) hz
      change 0 = eval (x+z) Q-eval x Q
      simp [Q,eval_functionalPolynomial,van]
    | succ i => rfl
  exact (quaternaryOutputs_variationDimension N Z (J.map I) diff).trans
    (Nat.add_le_add_right (Submodule.finrank_map_le I J) _)

/-- Seven independent outputs with a base line force the conjugate free
plane to have zero projection in all four normal directions. -/
theorem sevenOutput_singleLine_freePlane_stable {k : Type} [Field k] {n : ℕ}
    (E : Endpoint k n 7 4) (indep : LinearIndependent (Alg k) E.H)
    (line : singleLine (endpointNormalForms E indep).base) (two : (2:Alg k)≠0)
    (σ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricEndpointFreePlane E)=geometricEndpointFreePlane E := by
  let K := Alg k
  let M := endpointNormalForms E indep
  let Z := (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)
  obtain ⟨J,rk,variation⟩ := endpointConjugate_variationRank E two σ
  change finrank K J ≤ finrank K Z at rk
  have coarse := quaternaryOutputs_variationDimension M Z J variation
  change 7 ≤ finrank K J+(4-finrank K Z).multichoose 2 at coarse
  have four : finrank K Z ≤ 4 := Z.finrank_le.trans_eq (finrank_fin_fun K)
  have low : finrank K Z ≤ 1 := by
    generalize hr : finrank K Z = r at *
    interval_cases r <;> norm_num [Nat.multichoose_eq] at * <;> omega
  obtain ⟨U,dim,base⟩ := normalForms_singleLine_zeroFiber M line
  obtain ⟨y,hy,outside⟩ := not_le_iff_exists_mem_notMem.mp (show ¬ U≤Z from fun incl ↦
    (by omega : ¬2≤finrank K Z) (dim ▸ Submodule.finrank_mono incl))
  have fine := variationDimension_of_outsideBasePoint M Z J variation outside (show y∈M.fiber 0 from base.symm ▸ hy)
  change 8 ≤ finrank K J+(4-finrank K Z).multichoose 2 at fine
  have zero : finrank K Z=0 := by
    by_contra h
    rw [show finrank K Z=1 by omega] at fine
    rw [show (4-1 : ℕ).multichoose 2=6 by rw [Nat.multichoose_eq]; decide] at fine
    omega
  apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
  intro p hp
  have mem : endpointNormalProjection E p∈Z := ⟨p,hp,rfl⟩
  exact (Submodule.mem_bot _).mp (Submodule.finrank_eq_zero.mp zero ▸ mem)

/-- The descended presentation has the same single base line and the
same geometric fibre dimensions. All eleven effective coordinates of the
original cubic stay over the ground field. -/
theorem sevenOutput_singleLine_rationalFrame {k : Type} [Field k] [IsGalois k (Alg k)]
    {F : Poly k 11} (hom : F.IsHomogeneous 3) (two : (2:Alg k)≠0)
    (model : geomNormal F 4 7 (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
      ∀ y≠0,affineDim (M.fiber y)≤1)) :
    ∃ (e : Vec k 11 ≃ₗ[k] (Vec k 7 × Vec k 4)) (H : NormalForms k 4 7)
      (N : NormalForms (Alg k) 4 7), singleLine N.base ∧ N.genericallyFinite ∧
      (∀ y≠0,affineDim (N.fiber y)≤1) ∧ (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      ∀ a x, eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨M,⟨L,onto,values⟩,line,gen,small⟩ := model
  let K := Alg k
  have dims : finrank K (Vec K 11)=finrank K (Vec K 7 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 11 7 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  have stable := sevenOutput_singleLine_freePlane_stable E M.independent line two
  obtain ⟨e,H,N,S,D,read,defined,phase⟩ := stablePlane_rationalNormalFrame hom M J values
    (fun σ x hx ↦ show extendVec σ.toRingHom x∈geometricEndpointFreePlane E from
      stable σ ▸ (show extendVec σ.toRingHom x∈geometricPlaneAction 11 σ (geometricEndpointFreePlane E) from ⟨x,hx,rfl⟩))
  refine ⟨e,H,N,?_,M.genericallyFinite_changeOutputCoordinates N S D read gen,?_,defined,phase⟩
  · obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
    let W := U.comap S.toLinearMap
    have rank := (Submodule.equivMapOfInjective S.toLinearMap S.injective W).finrank_eq
    rw [Submodule.map_comap_eq_of_surjective S.surjective] at rank
    refine ⟨W,rank.trans dim,Set.ext fun y ↦ ?_⟩
    change N.mapValue y.rep=0 ↔ S y.rep∈U
    rw [read,D.map_eq_zero_iff]
    exact Set.ext_iff.mp fibre _
  · intro y ny
    have pull : N.fiber y=S.toLinearMap ⁻¹' M.fiber (D.symm y) := by
      ext x
      change N.mapValue x=y ↔ M.mapValue (S x)=D.symm y
      rw [read,D.eq_symm_apply]
    rw [pull,affineDim_surjection_preimage _ S.surjective,S.ker,finrank_bot,Nat.cast_zero,add_zero]
    exact small _ (fun hz ↦ ny (D.symm.map_eq_zero_iff.mp hz))

/-- For seven outputs the four nonopposite rows of `Claim.singleLineSmallFibers` follow from
`Claim.topDegreeTwists` for every geometric presentation. A single deleted locus works for
every additive character, displacement and dual frequency. -/
theorem sevenOutput_singleLine_nonoppositeRows (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k 11), F.IsHomogeneous 3 →
      geomNormal F 4 7 (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
      ∃ Z : Set (Vec (Alg k) 11), complexity Z 23 ∧ codimAtLeast Z 2 ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 →
        rows (fun s : Vec k (11+11) ↦ if front s=0 then 0 else scalarPiece ψ F {x | ¬geomGrid Z x}
          (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s)) (finiteSupportTable (singleLinePairRow 7)) b C := by
  classical
  obtain ⟨C,b,p,pos,estimate⟩ := singleLine_splitNonoppositeRows top 7 (by decide)
  refine ⟨C,b,max p 2,pos,?_⟩
  intro k _ _ char F hom shape
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  have two : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd
  obtain ⟨e,H,N,line,gen,small,over,form⟩ := sevenOutput_singleLine_rationalFrame hom two shape
  obtain ⟨Z,cx,cod,_,all⟩ := estimate k (by omega) F e H N line gen small over form
  refine ⟨Z,cx,cod,?_⟩
  intro ψ nt
  obtain ⟨U,sets,bounds⟩ := all ψ nt
  refine ⟨U,sets,fun z ↦ ?_⟩
  obtain ⟨a,mem,grid,cap⟩ := bounds z
  refine ⟨a,mem,grid,?_⟩
  by_cases zero : front z=0
  · simpa only [zero,ite_true,norm_zero] using (norm_nonneg _).trans cap
  · simpa only [zero,ite_false] using cap

/-- The full seven-output branch of `Claim.singleLineSmallFibers` over a fixed number field,
uniform in the equation, original vertex and height. -/
theorem sevenOutput_singleLine_sharp (top : Claim.topDegreeTwists)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 7 F) := by
  apply singleLine_sharp_of_nonopposite 7 (by decide) _ K n
  obtain ⟨C,b,p,pos,estimate⟩ := sevenOutput_singleLine_nonoppositeRows top
  refine ⟨p,23,b,finiteSupportTable (singleLinePairRow 7),C,pos.le,?_,?_⟩
  · intro a ha
    calc
      _ ≤ 5*(7:ℝ)+4 := singleLinePairRow_fifth (f:=7) (by decide) (by decide) a ha
      _ = _ := by norm_num
  · intro k _ _ F char geo model
    exact estimate k ((le_max_right ..).trans_lt char) F geo.1 model

end DimensionGrowth
