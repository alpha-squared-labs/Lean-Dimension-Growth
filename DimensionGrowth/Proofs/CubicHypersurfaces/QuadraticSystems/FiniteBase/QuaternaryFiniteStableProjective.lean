/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteStablePrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.FiniteProjectiveBaseSpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization

/-! At eight through ten outputs the geometric free plane descends at
the counting primes. The original height estimate follows for the whole
finite-base family, also when the number-field frame is only geometric. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

theorem quaternaryFinite_genericOutputTests (f : ℕ) : NormalOutputTests 4 f
    (fun _ _ M ↦ M.base.Finite ∧ M.genericallyFinite) := by
  intro R _ Q
  obtain ⟨U,base⟩ := finiteProjectiveBase_reductionTests Q
  obtain ⟨V,gen⟩ := genericallyFiniteOutput_reductionTests Q
  refine ⟨U∪V,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new ⟨finite,generic⟩
  exact ⟨base k l φ ψ (fun _ h ↦ same _ (Finset.mem_union_left _ h)) M N
    (fun i ↦ (old i).symm) (fun i ↦ (new i).symm) finite,
    gen k l φ ψ (fun _ h ↦ same _ (Finset.mem_union_right _ h)) M N
      (fun i ↦ (old i).symm) (fun i ↦ (new i).symm) generic⟩

/-- A finite-base generic system in a stably descended subfamily has the
sharp bound whenever its reduction tests preserve that subfamily. -/
theorem quaternaryFinite_stableSharp_of_tests (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists)
    (K : Type) [Field K] [NumberField K] (f n : ℕ) (lo : 6≤f) (hi : f≤10)
    (P : (k : Type) → [Field k] → NormalForms k 4 f → Prop) (tests : NormalSystemTests 4 f P)
    (inside : ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 f),P k M →
      M.base.Finite ∧ M.genericallyFinite ∧ (8≤f ∨ ¬ramifiedResidualBase M)) :
    sharp K n (fun F _ ↦ geomNormal F 4 f (P (Alg K))) := by
  by_cases fit : f+4≤n
  swap
  · refine ⟨1,one_pos,?_⟩
    rintro F _ _ _ ⟨M,⟨L,onto,_⟩,_⟩
    exact (fit (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim
  obtain ⟨p,c,cp,T,box⟩ := quaternaryFinite_stablePrimeBox budget difference gauss endpoint top K f n lo hi fit
  apply sharp_of_scaledIntegralBoxes K n _ (fun geo nz model ↦ geomNormal_cubic_scale geo.1 nz model)
  apply cubicIntegralBox_of_residueEstimate good K n p (fun k _ G ↦ geomNormal G 4 f (P (Alg k)))
    (4/5) (6/5) (by norm_num) (by norm_num)
  · obtain ⟨D,cert⟩ := normalPresentation_systemCertificate K n 4 f P tests
    refine ⟨D,?_⟩
    rintro F B two hom width G geo ⟨M,model,cond⟩
    obtain ⟨z,nz,sz,spec⟩ := cert F B two hom width geo M model
    refine ⟨z,nz,sz,?_⟩
    intro l _ ρ away
    obtain ⟨integral,_,N,pres,_,member⟩ := spec l ρ away
    exact ⟨integral,N,pres,member cond⟩
  · refine ⟨c,cp,T,?_⟩
    intro B large I J small big apart
    let : J.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field J
    rintro F hom nz high G geo ⟨M,model,member⟩
    exact box B large I J small big apart F hom nz high geo ⟨M,model,inside _ M member⟩

/-- The complete eight-, nine- and ten-output part of `Claim.finiteFourNormalBase`, with all
heights and all vertices of the original geometrically integral cubic. -/
theorem quaternaryFinite_eightThroughTen_sharp (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists)
    (K : Type) [Field K] [NumberField K] (f n : ℕ) (many : 8≤f) (hi : f≤10) :
    sharp K n (fun F _ ↦ geomNormal F 4 f (fun M ↦ M.base.Finite)) := by
  obtain ⟨C,pos,count⟩ := quaternaryFinite_stableSharp_of_tests good budget difference gauss endpoint top K f n (by omega) hi
    (fun _ _ M ↦ M.base.Finite ∧ M.genericallyFinite) (normalSystemTests_of_output (quaternaryFinite_genericOutputTests f))
    (fun _ _ _ _ h ↦ ⟨h.1,h.2,Or.inl many⟩)
  refine ⟨C,pos,?_⟩
  rintro F geo B two ⟨M,model,base⟩
  exact count F geo B two ⟨M,model,base,quaternary_sevenOutputs_genericallyFinite M (by omega)⟩

end DimensionGrowth
