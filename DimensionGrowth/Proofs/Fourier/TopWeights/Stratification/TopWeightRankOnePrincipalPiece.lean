/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightAllAffineTateClass
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightComponentStrata
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalChartGeometry
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightScalarPointCount

/-! The rank-one top weight on a smooth principal stratum has constant
endomorphism trace one over every extension. The scalar compact spectrum
therefore realizes its entire End datum in every dimension. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
open Deligne EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k : Type} [Field k] [Fintype k] {p n b : ℕ} (H : EtaleData) (trace : Claim.traceAndWeights H)
    (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (i : ℕ)

include trace odd desc size nt in
/-- At a point of geometric weight multiplicity one the ratio of the
unique selected root with itself is one, over every finite extension. -/
theorem endTrace_eq_one_of_rankOne (F : TopWeightExtension k) (z : Vec F.carrier p)
    (one : H.weightRank A ψ (extendVec F.embedding.toRingHom z) i i = 1) : F.endTrace H A ψ i z = 1 := by
  classical
  let Z := (H.eigenvalues A ψ F.embedding z i).filter (fun u ↦ ‖u‖ = (residueSize F.carrier)^((i:ℝ)/2))
  have spec := ((trace k p n A ψ odd desc ⟨b,size⟩ nt F.carrier F.embedding z).1 i).2.2.1 (i:ℤ)
  obtain ⟨u,eq⟩ := Multiset.card_eq_one.mp (show Z.card = 1 by simpa [Z] using spec.symm.trans one)
  have mem : u ∈ Z := eq ▸ Multiset.mem_singleton_self u
  have norm := (Multiset.mem_filter.mp mem).2
  have nz : u ≠ 0 := norm_pos_iff.mp (norm.symm ▸ Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  change Z.sum * (Z.map (fun v ↦ v⁻¹)).sum = 1
  simp [eq,nz]

variable {K : Type} [Field K] [Fintype K] [Algebra k K] [Algebra K (Alg k)] [IsScalarTower k K (Alg k)]
  (I : Ideal (Poly K p)) (g : Poly K p) (d : ℕ)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "X" => Spec (.of (R))
local notation "f" => Spec.algebraMap K (R)
local notation "S" => principalParameterLocus (k:=k) I g
variable [LocallyOfFiniteType (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]
  [SmoothOfRelativeDimension d (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]
  [ConnectedSpace (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]
  [ConnectedSpace ↥(Limits.pullback (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))
    (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]

include trace odd desc size nt in
/-- The original highest roots can vary freely with the geometric point.
Multiplicity one makes their End traces the actual finite-field point counts
of the same smooth, geometrically connected principal chart. -/
theorem rankOnePrincipalTopWeightPiece (one : ∀ z ∈ (S), H.weightRank A ψ z i i = 1) :
    TopWeightPiece H A ψ i d (S) := by
  classical
  refine Or.inr ⟨fun z hz ↦ (one z hz).trans_ne one_ne_zero,?_⟩
  obtain ⟨F,alg,tower,compat,degree⟩ := topWeightExtensions_overDefinitionField k K
  let B := BigEtaleSite.containing (X)
  let U := B.obj (X) (BigEtaleSite.contains_containing _)
  have : IsLocallyNoetherian (X) := LocallyOfFiniteType.isLocallyNoetherian (f)
  let J : CompactificationOf (Over.mk (f)) := Classical.choice IsCofiltered.nonempty
  let prime := ringChar K
  have : CharP K prime := ringChar.charP K
  have : Fact prime.Prime := ⟨CharP.char_is_prime K prime⟩
  obtain ⟨q,_,card⟩ := FiniteField.card K prime
  have hp : 2 ≠ prime := fun eq ↦ odd ((Algebra.ringChar_eq k K).trans eq.symm)
  have : Nonempty (X) := ConnectedSpace.toNonempty
  let x := GeometricPoint.ofPoint (X) (Classical.arbitrary (X))
  let e := geometricCoefficientEmbedding.comp (algebraMap ℚ_[2] Coeff)
  let unitRep := (1 : EtaleFundamentalGroup (X) x →* GL (Fin 1) ℚ_[2])
  let G := LAdicSheaf.representationSheaf B U x unitRep continuous_const
  let P (j : ℕ) := (arithmeticCompactPolynomial B U (f) J prime q card hp e G j).roots
  have sizes (m : ℕ) (hm : 0 < m) : residueSize (F m).carrier = (residueSize K)^m := by
    change (Fintype.card (F m).carrier : ℝ) = (Fintype.card K:ℝ)^m
    rw [Module.card_eq_pow_finrank (K:=K),degree m hm,Nat.cast_pow]
  have base : residueSize (F 1).carrier = residueSize K := (sizes 1 (by decide)).trans (pow_one _)
  obtain ⟨ls,mixed,realize⟩ := scalarRepresentation_weights B U (f) prime q x e
  apply topWeightEndomorphismData_of_compactPowers H A ψ i d (S) F (fun m hm ↦ base ▸ sizes m hm) P
  · intro a _ u hu
    obtain ⟨w,bound,norm⟩ := arithmeticCompact_rootWeight B U (f) J prime q card hp e G 0 ls mixed realize a u
      (Polynomial.isRoot_of_mem_roots hu)
    exact ⟨w,by simpa using bound,by rwa [base]⟩
  · have tate := affineParameter_scalarTateEigenvalue (R) B U (f) d (Iso.refl _) (Category.id_comp _) J prime q card hp x e
    let op := (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U 2 (f) J (Alg K) prime q card G (2*d:ℕ)).hom
    have := arithmeticCompact_finite B U (f) J prime q card hp G ((2*d:ℕ):ℤ)
    have root := ((Module.End.hasEigenvalue_iff_isRoot_charpoly op _).mp tate).map e
    have mem := (Polynomial.mem_roots ((op.charpoly_monic.map e).ne_zero)).mpr root
    rw [base]
    simpa only [P,arithmeticCompactPolynomial,op,residueSize,map_pow,map_natCast,Complex.ofReal_natCast] using mem
  · intro m hm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    let pts := (F (j+1)).points (S)
    have terms (v) (hv : v ∈ pts) : (F (j+1)).endTrace H A ψ i v = 1 :=
      endTrace_eq_one_of_rankOne H trace A ψ odd desc size nt i _ v (one _ ((F (j+1)).mem_points.mp hv))
    have eq := Nat.card_congr (principalParameterFieldPoints I g (F (j+1)) (compat _))
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at eq
    calc
      _ = (pts.card : ℂ) := by rw [Finset.sum_congr rfl terms]; simp [pts]
      _ = _ := (congrArg (fun t : ℕ ↦ (t:ℂ)) eq).trans (scalarRepresentation_pointCountPowers B U (f) J prime q card hp x e
        d (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d (f)).le (F (j+1)).carrier j (degree _ hm))

end DimensionGrowth
