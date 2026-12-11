/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityTopClosureShift
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityTopClosureShift
import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionByZero
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition

/-! In every degree at least two above twice the boundary dimension, the actual compact
coefficient module can be computed on a common principal open of the reduced closure. This permits
several consecutive high degrees of the `Claim.nonsplitOrthogonality` comparison when the
constructible masks omit a small boundary. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom FourierConstructibleCurve EllipticArtinSchreier
  ArtinSchreierTwist.FiniteCoefficients
open scoped ZeroObject
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k

/-- A principal open in the reduced affine closure, chosen to contain the mask. -/
def polynomialMaskWindow (I : Ideal (Poly Ω n)) (w : Poly Ω n) : (Spec (.of (Poly Ω n ⧸ I))).Opens :=
  PrimeSpectrum.basicOpen (Ideal.Quotient.mk I w)

/-- The closed complement of the retained interior inside the specified principal open.
Divisors excluded from the common window do not contribute to its dimension. -/
def polynomialMaskBoundary (S : Set (Vec Ω n)) (cx : ∃ b, complexity S b) (w : Poly Ω n) :
    (polynomialMaskWindow (vanishingIdeal Ω S) w).toScheme.IdealSheafData :=
  let W := polynomialMaskWindow (vanishingIdeal Ω S) w
  Scheme.IdealSheafData.vanishingIdeal
    (⟨(W.ι ⁻¹' interior (fourierSchemeDomain S cx.choose_spec))ᶜ,
      (isOpen_interior.preimage W.ι.continuous).isClosed_compl⟩ : Closeds _)

private def polynomialWindowModule (I : Ideal (Poly Ω n)) (P w : Poly Ω n) (odd : ringChar k ≠ 2)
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
    let W := polynomialMaskWindow I w
    exact (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
      ((fourierIntegralLevelDiagram (k := k) r ⋙ arithmeticPullback W.ι (ModuleCat.{0} (Λ))) ⋙
        fourierCompactModuleFunctor (W.ι ≫ C.j) (Λ) q))

private def compactTowerOnSupportedOpen {R : Type} [CommRing R] {V X Y : Scheme.{0}}
    (w : V ⟶ X) [IsOpenImmersion w] (j : X ⟶ Y) [IsOpenImmersion j]
    {J : Type} [SmallCategory J] (D : J ⥤ ModSheaf X R)
    (outside : ∀ (a : J) (x : X), x ∉ Set.range w →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (D.obj a))) (q : ℕ) :
    D ⋙ fourierCompactModuleFunctor j R q ≅
      (D ⋙ arithmeticPullback w (ModuleCat.{0} R)) ⋙ fourierCompactModuleFunctor (w ≫ j) R q := by
  let adj := extensionByZeroAdjunction (R := R) w
  let ε := Functor.whiskerLeft D adj.counit
  have each (a) : IsIso (ε.app a) := extensionByZeroCounit_isIso_of_boundary w _ (outside a)
  have : IsIso ε := NatIso.isIso_of_isIso_app ε
  let comp := Functor.isoWhiskerRight (EndpointOrthogonality.compactOpenExtensionComp w j R) (fourierModuleCohomologyFunctor Y R q)
  let res := arithmeticPullbackOpenRestriction (ModuleCat.{0} R) w
  exact Functor.isoWhiskerRight (asIso ε).symm (fourierCompactModuleFunctor j R q) ≪≫
    Functor.isoWhiskerLeft (D ⋙ etaleModuleOpenRestriction w R) comp ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft D res.symm) _

private theorem compact_on_closure_above_boundary (S : Set (Vec Ω n)) (P w : Poly Ω n)
    (cx : ∃ b, complexity S b) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (d i : ℕ)
    (inside : fourierSchemeDomain S cx.choose_spec ⊆ (polynomialMaskWindow (vanishingIdeal Ω S) w).carrier)
    (dim : topologicalKrullDim (polynomialMaskBoundary S cx w).subscheme ≤ d)
    (high : 2*d+1 < i) :
    Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ i ≅
      polynomialWindowModule (vanishingIdeal Ω S) P w odd ι ψ i) := by
  classical
  by_cases pt : S.Nonempty
  case neg =>
    obtain rfl := Set.not_nonempty_iff_eq_empty.mp pt
    have empty : vanishingIdeal Ω (∅ : Set (Vec Ω n)) = ⊤ := top_unique (fun _ _ _ hx ↦ hx.elim)
    rw [geometricPolynomialCompactModule,dite_eq_right pt,polynomialWindowModule,dite_eq_left empty]
    exact ⟨Iso.refl _⟩
  let M := polynomialConstructibleModel S P cx pt
  let A := fourierComponentRing S
  have : Nontrivial A := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := ((algebraMap Ω A).comp (algebraMap k Ω)).toAlgebra
  let C := (fourierAmbientCoverModel (k := k) (K := Ω) M.phase).base
  let W := polynomialMaskWindow (vanishingIdeal Ω S) w
  let U : W.toScheme.Opens := ⟨W.ι ⁻¹' interior M.locus,isOpen_interior.preimage W.ι.continuous⟩
  let I := polynomialMaskBoundary S cx w
  have out : Set.range I.subschemeι = (Set.range U.ι)ᶜ := by
    rw [Scheme.Opens.range_ι]
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have : NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U.toScheme := {}
  have proper : vanishingIdeal Ω S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [polynomialWindowModule,dite_eq_right proper]
  refine ⟨(geometricPolynomialCompactModule_onConstructibleModel S P cx pt odd ι ψ _).some ≪≫
    M.compactModuleOnModel_of_curveBaseChange EndpointOrthogonality.properCurveBaseChange C odd ι ψ (q+1) ≪≫
    (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso ?_)⟩
  let T := fourierIntegralLevelDiagram (k := k) M.phase
  have ann (a : ℕᵒᵖ) := fourierIntegralLevelDiagram_annihilator (k := k) M.phase a.unop
  let D := T ⋙ M.cut
  let pb := arithmeticPullback W.ι (ModuleCat.{0} (Λ))
  have : pb.Additive := pb.additive_of_preserves_binary_products
  let rst := compactTowerOnSupportedOpen W.ι C.j D (fun a x hx ↦
    (M.cut_stalks (T.obj a) _ (geometricPoint x)).2 (by
      simp only [geometricPoint_image]
      exact fun m ↦ hx ((Scheme.Opens.range_ι W).symm ▸ inside m))) (q+1)
  let cut := EndpointOrthogonality.compactTowerExciseBoundary U.ι (W.ι ≫ C.j) (D ⋙ pb) I.subschemeι C.p out d dim
    (fun a ↦ ⟨a.unop,coefficientAnnihilator_map pb (coefficientAnnihilator_map M.cut (ann a))⟩) q (by omega)
  let uncut := EndpointOrthogonality.compactTowerExciseBoundary U.ι (W.ι ≫ C.j) (T ⋙ pb) I.subschemeι C.p out d dim
    (fun a ↦ ⟨a.unop,coefficientAnnihilator_map pb (ann a)⟩) q (by omega)
  let v := U.ι ≫ W.ι
  have sub : Set.range v ⊆ M.locus := by
    rintro _ ⟨x,rfl⟩
    exact interior_subset x.property
  let r := arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) v
  let a := arithmeticPullbackComp (ModuleCat.{0} (Λ)) U.ι W.ι
  let eq := (Functor.isoWhiskerLeft D a).symm ≪≫ Functor.isoWhiskerLeft D r ≪≫
    M.cut_openRestrictionTower v sub ≪≫ (Functor.isoWhiskerLeft T r).symm ≪≫ Functor.isoWhiskerLeft T a
  exact rst ≪≫ cut ≪≫ Functor.isoWhiskerRight eq _ ≪≫ uncut.symm

/-- Equality of closures gives comparison in all degrees above the two boundary cutoffs,
even if neither mask is locally closed. -/
theorem geometricPolynomialCompactModule_of_smallBoundaries (S T : Set (Vec Ω n)) (P w : Poly Ω n)
    (cx : ∃ b, complexity S b) (cy : ∃ b, complexity T b) (same : vanishingIdeal Ω S = vanishingIdeal Ω T)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d i : ℕ)
    (xs : fourierSchemeDomain S cx.choose_spec ⊆ (polynomialMaskWindow (vanishingIdeal Ω S) w).carrier)
    (xt : fourierSchemeDomain T cy.choose_spec ⊆ (polynomialMaskWindow (vanishingIdeal Ω T) w).carrier)
    (ds : topologicalKrullDim (polynomialMaskBoundary S cx w).subscheme ≤ d)
    (dt : topologicalKrullDim (polynomialMaskBoundary T cy w).subscheme ≤ d) (high : 2*d+1 < i) :
    Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ i ≅
      geometricPolynomialCompactModule T P cy odd ι ψ i) := by
  let a := (compact_on_closure_above_boundary S P w cx odd ι ψ d i xs ds high).some
  let b := (compact_on_closure_above_boundary T P w cy odd ι ψ d i xt dt high).some
  exact ⟨a ≪≫ eqToIso (congrArg (fun I ↦ polynomialWindowModule I P w odd ι ψ i) same) ≪≫ b.symm⟩

/-- Two masks have the same closure and lie in the same principal open, where the
complement of each retained interior has dimension at most d. -/
def MaskClosuresWithBoundaryBound (S T : Set (Vec Ω n))
    (cx : ∃ b, complexity S b) (cy : ∃ b, complexity T b) (d : ℕ) : Prop :=
  ∃ w : Poly Ω n, vanishingIdeal Ω S = vanishingIdeal Ω T ∧
    fourierSchemeDomain S cx.choose_spec ⊆ (polynomialMaskWindow (vanishingIdeal Ω S) w).carrier ∧
    fourierSchemeDomain T cy.choose_spec ⊆ (polynomialMaskWindow (vanishingIdeal Ω T) w).carrier ∧
    topologicalKrullDim (polynomialMaskBoundary S cx w).subscheme ≤ d ∧
    topologicalKrullDim (polynomialMaskBoundary T cy w).subscheme ≤ d

open EndpointOrthogonality
variable {f t : ℕ}

/-- A locally closed replacement may change both the original mask and the reduced
incidence along small boundaries. The size bound on the replacement need only exist. -/
def Endpoint.HasSmallBoundaryModel (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (cx : ∃ b, complexity E.openSet b) (u : ℕ) : Prop :=
  ∃ (S : Set (Vec Ω n)) (stable : ∀ (σ : Ω ≃ₐ[k] Ω) x, extendVec σ.toRingHom x ∈ S ↔ x ∈ S)
    (period : ∀ w ∈ endpointGaloisHull E, ∀ x, x+w ∈ S ↔ x ∈ S) (cy : ∃ b, complexity S b) (d : ℕ),
    let T := E.withPeriodicMask S stable period
    2*d+1 ≤ u ∧ LocallyClosedMask (T.scalarZeroSection ⁻¹' T.originalScalarDomain h pair) ∧
    MaskClosuresWithBoundaryBound (E.originalScalarDomain h pair) (T.originalScalarDomain h pair)
      (E.scalarDomain_constructible h pair cx) (T.scalarDomain_constructible h pair cy) (f+d) ∧
    MaskClosuresWithBoundaryBound ((E.reduced h l pair).domain 0) ((T.reduced h l pair).domain 0)
      (E.reducedDomain_constructible h l pair cx) (T.reducedDomain_constructible h l pair cy) d

/-- The original and reduced compact modules of the actual endpoint satisfy the full shift above
the boundary threshold. In particular the high-degree vanishing in `Claim.nonsplitOrthogonality`
transfers. -/
theorem Endpoint.scalarCompactShift_of_smallBoundaryModel (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (cx : ∃ b, complexity E.openSet b) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (nt : ψ ≠ 1) (u : ℕ) (model : E.HasSmallBoundaryModel h l pair cx u) (q : ℕ) (high : u < q) :
    Nonempty (E.originalScalarCompactModule h l pair cx odd ι ψ (2*f+q) ≅
      E.reducedScalarCompactModule h l pair cx odd ι ψ q) := by
  obtain ⟨S,stable,period,cy,d,bound,loc,⟨wo,so,xo₁,xo₂,do₁,do₂⟩,⟨wr,sr,xr₁,xr₂,dr₁,dr₂⟩⟩ := model
  let T := E.withPeriodicMask S stable period
  let a := (geometricPolynomialCompactModule_of_smallBoundaries _ _ (geometric (E.originalScalarPolynomial h l)) wo
    (E.scalarDomain_constructible h pair cx) (T.scalarDomain_constructible h pair cy) so odd ι ψ (f+d) (2*f+q)
    xo₁ xo₂ do₁ do₂ (by omega)).some
  let b := (geometricPolynomialCompactModule_of_smallBoundaries _ _ (E.scalarSlicePolynomial h l 0) wr
    (E.reducedDomain_constructible h l pair cx) (T.reducedDomain_constructible h l pair cy) sr odd ι ψ d q
    xr₁ xr₂ dr₁ dr₂ (by omega)).some
  let e := ((T.scalarCompactShift_of_locallyClosedSection h l pair cy properCurveBaseChange odd ι ψ nt loc).2 q).some
  exact ⟨a ≪≫ e ≪≫ b.symm⟩

end DimensionGrowth
