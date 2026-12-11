/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityBoundaryTowerExcision
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperCurveInput
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCurveNormalMask
import TauCeti.Topology.Constructible.Basic
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.Irreducible

/-! Top compact cohomology of the actual geometric rank model of a
constructible polynomial phase on its entire reduced affine closure. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
namespace DimensionGrowth.ConstructiblePhaseModel
open EtaleCompactSections EtaleLinearHom FourierConstructibleCurve EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)}
    {v : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) S v)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "V" => Spec (.of (A))
local notation "Λ" => Integral k

omit [Fintype k] in
/-- The scheme interior meets every component of the reduced affine closure. -/
theorem dense_interiorLocus : Dense (interior M.locus) := by
  apply M.constructible.dense_interior
  have eq : PrimeSpectrum.vanishingIdeal M.locus = ⊥ := by
    apply bot_unique
    intro t ht
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective t
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    let y := (⟨x,zeroLocus_vanishingIdeal_le S hx⟩ : zeroLocus Ω (vanishingIdeal Ω S))
    exact (PrimeSpectrum.mem_vanishingIdeal ..).mp ht (affinePoint S y) ((M.membership y).mpr hx)
  rw [dense_iff_closure_eq,←PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,eq,PrimeSpectrum.zeroLocus_bot]

omit [Fintype k] in
private theorem interiorBoundaryDimension (e : ℕ) (dim : affineDim S ≤ (e+1 : ℕ)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ (V)), IsClosedImmersion i ∧
      Set.range i = (Set.range M.interiorOpen.ι)ᶜ ∧ topologicalKrullDim Z ≤ e := by
  let O := M.interiorOpen
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨(O : Set (V))ᶜ,O.isOpen.isClosed_compl⟩ : Closeds (V))
  let i := I.subschemeι
  have rangeI : Set.range i = (Set.range O.ι)ᶜ := by
    rw [Scheme.Opens.range_ι]
    change Set.range I.subschemeι.base = _
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨_,i,inferInstance,rangeI,?_⟩
  have miss (C : Set (V)) (mem : C ∈ irreducibleComponents (V)) : ¬ C ⊆ closure (Set.range i) := by
    rw [i.isClosedEmbedding.isClosed_range.closure_eq,rangeI,Scheme.Opens.range_ι]
    obtain ⟨x,hx,ho⟩ := dense_iff_inter_open.mp M.dense_interiorLocus (interior C) isOpen_interior
      (NoetherianSpace.finite_irreducibleComponents.nonempty_interior_of_mem_irreducibleComponents mem)
    exact fun cont ↦ (cont (interior_subset hx)) ho
  have lower := i.isClosedEmbedding.isInducing.topologicalKrullDim_add_one_le_of_forall_not_subset miss
  have upper := lower.trans ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (A)).trans_le dim)
  cases h : topologicalKrullDim I.subscheme with
  | bot => exact bot_le
  | coe a =>
    rw [h] at upper
    cases a with
    | top => exact False.elim ((ENat.natCast_lt_top (e+1)).not_ge (by exact_mod_cast upper))
    | coe a =>
      have le : a+1 ≤ e+1 := by exact_mod_cast upper
      exact_mod_cast Nat.le_of_succ_le_succ le

/-- In degree 2(e+1) the actual constructible compact module equals that of
the uncut polynomial coefficient tower on any compactification of its reduced
closure. The closure may be reducible and the original locus need only be
constructible. -/
def compactModuleOnClosureTop (C : TauCeti.Compactification (Spec.algebraMap Ω (A)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (e : ℕ) (dim : affineDim S ≤ (e+1 : ℕ)) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
    M.compactModule odd ι ψ (2*(e+1)) ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierIntegralLevelDiagram (k := k) M.phase ⋙ fourierCompactModuleFunctor C.j (Λ) (2*(e+1)))) := by
  letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
  let T := fourierIntegralLevelDiagram (k := k) M.phase
  let U := M.interiorOpen
  have : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U.toScheme := {}
  let q := 2*e+1
  rw [show 2*(e+1) = q+1 by dsimp [q]; omega]
  apply (M.compactModuleOnModel_of_curveBaseChange EndpointOrthogonality.properCurveBaseChange C odd ι ψ (q+1)).trans
  apply (ModuleCat.extendScalars (specialize k ι ψ)).mapIso
  apply lim.mapIso
  apply Classical.choice
  obtain ⟨Z,i,closed,out,dimZ⟩ := M.interiorBoundaryDimension e dim
  have ann (t : ℕᵒᵖ) := fourierIntegralLevelDiagram_annihilator (k := k) M.phase t.unop
  let a := EndpointOrthogonality.compactTowerExciseBoundary U.ι C.j (T ⋙ M.cut) i C.p out e dimZ
    (fun t ↦ ⟨t.unop,coefficientAnnihilator_map M.cut (ann t)⟩) q (by dsimp [q]; omega)
  let b := EndpointOrthogonality.compactTowerExciseBoundary U.ι C.j T i C.p out e dimZ (fun t ↦ ⟨t.unop,ann t⟩) q (by dsimp [q]; omega)
  let r := arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) U.ι
  have sub : Set.range U.ι ⊆ M.locus := by rw [Scheme.Opens.range_ι]; exact interior_subset
  let w := Functor.isoWhiskerLeft (T ⋙ M.cut) r ≪≫ M.cut_openRestrictionTower U.ι sub ≪≫
    (Functor.isoWhiskerLeft T r).symm
  exact ⟨a ≪≫ Functor.isoWhiskerRight w _ ≪≫ b.symm⟩

end DimensionGrowth.ConstructiblePhaseModel

namespace DimensionGrowth
open scoped ZeroObject
open FourierConstructibleCurve EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k

/-- The same constructible model computes the actual geometric coefficient
module in every dimension, including the open-model branch in dimensions
zero and one. -/
theorem geometricPolynomialCompactModule_onConstructibleModel (S : Set (Vec Ω n)) (P : Poly Ω n)
    (cx : ∃ b, complexity S b) (pt : S.Nonempty) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (q : ℕ) : Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ q ≅
      (polynomialConstructibleModel S P cx pt).compactModule odd ι ψ q) := by
  classical
  let M := polynomialConstructibleModel S P cx pt
  unfold geometricPolynomialCompactModule
  rw [dite_eq_left pt]
  by_cases low : affineDim S ≤ 1
  · obtain ⟨A,B,closedA,closedB,eq⟩ := EndpointOrthogonality.locallyClosedMask_of_curve cx low
    have op := M.isOpen_locus_of_algebraicDifference closedA closedB eq
    let C := fourierConstructibleCompactification (vanishingIdeal Ω S) M.interiorOpen
    obtain ⟨a,b⟩ := M.geometricOpenModels_agree op EndpointOrthogonality.properCurveBaseChange C odd ι ψ q
    rw [dite_eq_left low,Subsingleton.elim (polynomialOpenModel S P cx pt low) (M.toOpenPhaseModel op)]
    exact ⟨a.some ≪≫ b.some.symm⟩
  · rw [dite_eq_right low]
    exact ⟨Iso.refl _⟩

private def uncutPolynomialCompactModule (I : Ideal (Poly Ω n)) (P : Poly Ω n) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (q : ℕ) : ModuleCat.{0} Coeff := by
  classical
  by_cases proper : I = ⊤
  · exact 0
  · let A := Poly Ω n ⧸ I
    letI : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr proper
    letI : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
    letI := ((algebraMap Ω A).comp (algebraMap k Ω)).toAlgebra
    let r := Ideal.Quotient.mk I P
    let C := (fourierAmbientCoverModel (k := k) (K := Ω) r).base
    exact (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
      (fourierIntegralLevelDiagram (k := k) r ⋙ fourierCompactModuleFunctor C.j (Λ) q))

private theorem top_on_vanishingIdeal (S : Set (Vec Ω n)) (P : Poly Ω n)
    (cx : ∃ b, complexity S b) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (e : ℕ) (dim : affineDim S ≤ (e+1 : ℕ)) :
    Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ (2*(e+1)) ≅
      uncutPolynomialCompactModule (vanishingIdeal Ω S) P odd ι ψ (2*(e+1))) := by
  classical
  by_cases pt : S.Nonempty
  case neg =>
    obtain rfl := Set.not_nonempty_iff_eq_empty.mp pt
    have empty : vanishingIdeal Ω (∅ : Set (Vec Ω n)) = ⊤ := top_unique (fun _ _ _ hx ↦ hx.elim)
    rw [geometricPolynomialCompactModule,dite_eq_right pt,uncutPolynomialCompactModule,dite_eq_left empty]
    exact ⟨Iso.refl _⟩
  let M := polynomialConstructibleModel S P cx pt
  let : Nontrivial (fourierComponentRing S) :=
    (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := ((algebraMap Ω (fourierComponentRing S)).comp (algebraMap k Ω)).toAlgebra
  let C := (fourierAmbientCoverModel (k := k) (K := Ω) M.phase).base
  have proper : vanishingIdeal Ω S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  rw [uncutPolynomialCompactModule,dite_eq_right proper]
  exact ⟨(geometricPolynomialCompactModule_onConstructibleModel S P cx pt odd ι ψ _).some ≪≫
    M.compactModuleOnClosureTop C odd ι ψ e dim⟩

/-- Two constructible masks with the same reduced affine closure
give isomorphic actual top compact modules for the same polynomial. -/
theorem geometricPolynomialCompactModule_top_of_sameClosure (S T : Set (Vec Ω n)) (P : Poly Ω n)
    (cx : ∃ b, complexity S b) (cy : ∃ b, complexity T b)
    (same : vanishingIdeal Ω S = vanishingIdeal Ω T) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (e : ℕ) (dim : affineDim S ≤ (e+1 : ℕ)) :
    Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ (2*(e+1)) ≅
      geometricPolynomialCompactModule T P cy odd ι ψ (2*(e+1))) := by
  have eq : affineDim S = affineDim T := congrArg (fun I : Ideal (Poly Ω n) ↦ ringKrullDim (Poly Ω n ⧸ I)) same
  let a := (top_on_vanishingIdeal S P cx odd ι ψ e dim).some
  let b := (top_on_vanishingIdeal T P cy odd ι ψ e (eq ▸ dim)).some
  exact ⟨a ≪≫ eqToIso (congrArg (fun I ↦ uncutPolynomialCompactModule I P odd ι ψ (2*(e+1))) same) ≪≫ b.symm⟩

end DimensionGrowth
