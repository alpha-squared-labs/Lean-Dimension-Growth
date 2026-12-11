/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedParameterStrata
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilLisseParameterFibres
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzConstructibleLineStrata
/-! The locally constant fibres are the original finite-order compact
cohomology modules on the cartesian geometric fibres of the incidence. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open WeilDeformation PhasePair BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients CurveMarkedIdeal
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} {Λ : Type} [CommRing Λ] [Finite Λ]
  (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (F : EtaleModules.{0,0} Λ X)

abbrev geometricCompactFibre (z : GeometricPoint Y) (i : ℤ) : ModuleCat.{1} Λ :=
  (compactlySupportedCohomologyGroup.{0,0} z.residueField (pullback.snd f z.hom)
    (j.baseChange (IsPullback.of_hasPullback f z.hom)) Λ i).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleInverseImage.{0,0} Λ (pullback.fst f z.hom)).obj F))

/-- Base change on the geometric fibre for the actual coefficient in a
single degree, including derived compact cohomology in negative degrees. -/
def geometricCompactFibre_sections (z : GeometricPoint Y) (i : ℤ) :
    geometricSections Λ z (relativeCompactCohomology Λ f j F i) ≅ geometricCompactFibre f j F z i := by
  have : HasLimitsOfSize.{0,0} (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{0,0,1}
  have := isEquivalence_globalSections_of_isSepClosed z.residueField (ModuleCat.{1} Λ)
  let G := etaleModuleGlobalSections.{0,0} Λ (Spec (.of z.residueField))
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj F
  let H := (derivedLowerShriek.{0,0} f j Λ).obj K
  let sq := IsPullback.of_hasPullback f z.hom
  let change := compactlySupportedCohomologyGroupBaseChangeIso Λ sq j K (isTorsionPlus_of_finite Λ X K) i
  let q := compactlySupportedCohomologyGroup.{0,0} z.residueField (pullback.snd f z.hom) (j.baseChange sq) Λ i
  exact G.mapIso (etaleModuleInverseImageHomologyIso Λ z.hom H i) ≪≫
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso G i).app _).symm ≪≫ change ≪≫ q.mapIso
      ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (etaleModuleInverseImage.{0,0} Λ (pullback.fst f z.hom)) 0).app F)

variable {Z : Scheme.{0}} [ConnectedSpace Z] (a : Z ⟶ Y)

/-- A lisse stratum has linearly isomorphic compact cohomology modules on
any two geometric fibres, also over two different residue fields. -/
def geometricCompactFibre_stratumIso (i : ℤ)
    (lc : IsFiniteTypeLocallyConstant Λ Z.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} Λ a).obj (relativeCompactCohomology Λ f j F i)))
    (z t : GeometricPoint Z) :
    geometricCompactFibre f j F (z.map a) i ≅ geometricCompactFibre f j F (t.map a) i := by
  let H := relativeCompactCohomology Λ f j F i
  let V := (etaleModuleInverseImage.{0,0} Λ a).obj H
  let e (y : GeometricPoint Z) : geometricCompactFibre f j F (y.map a) i ≅ geometricSections Λ y V :=
    (geometricCompactFibre_sections f j F (y.map a) i).symm ≪≫
      (etaleModuleGlobalSections.{0,0} Λ (Spec (.of y.residueField))).mapIso
        (etaleModuleInverseImageCompObjIso Λ y.hom a H)
  exact e z ≪≫ lisseGeometricSectionsIso Λ z t V lc ≪≫ (e t).symm

variable {k A R₀ : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  [CommRing R₀] [IsNoetherianRing R₀] (ι : Coeff →+* ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
  (B : BigEtaleSite.{0}) (mem : B.Contains (Spec (.of R₀))) (π : Spec (.of A) ⟶ Spec (.of R₀))
  [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π] (J : CompactificationOf (Over.mk π))
local notation "qₙ" ψ:arg n:arg => (orderLevelMap ι ψ ((n:ℕ)+1)).comp (modPow k (n+1))
local notation "G" ψ:arg n:arg => finiteEtaleSignedCoefficient (qₙ ψ n) u et r (originalOrderCharacter ι ψ n)
local notation "Y₀" => B.obj (Spec (.of R₀)) mem

include mem in
/-- Each bounded coordinate part has constant geometric compact modules
at every finite order. The substitution field and the character are chosen
after the bound; the total chart and its coefficient field are fixed. -/
theorem signedOrder_boundedFibreModules (hA : B.Contains (Spec (.of A))) (unit : IsUnit u)
    (odd : ringChar k≠2) {K : Type} [Field K] [PerfectField K] (base : Spec (.of R₀) ⟶ Spec (.of K))
    [LocallyOfFiniteType base] (p : ℕ) (w : R₀ → ℕ) :
    ∃ N : ℕ,∀ (L : Type) [Field L] [IsAlgClosed L] (φ : R₀ →+* Poly L p), (∀ b,(φ b).totalDegree≤w b) →
      ∃ parts : List (Set (Vec L p)),parts.length≤N ∧ (∀ z, ∃ S∈parts,z∈S) ∧
      ∀ S∈parts,complexity S N ∧ ∀ z∈S,∀ t∈S,∀ (ψ : AddChar k ℂ) n i,
        let point (v : Vec L p) : GeometricPoint (Spec (.of R₀)) :=
          ⟨L,Spec.map (CommRingCat.ofHom ((MvPolynomial.eval v).comp φ))⟩
        Nonempty (geometricCompactFibre π J (G ψ n) (point z) i ≅
          geometricCompactFibre π J (G ψ n) (point t) i) := by
  classical
  obtain ⟨N,s,ls,irr,parts,lc⟩ := signedOrder_boundedParameterStrata ι u et r B mem π J hA unit odd base p w
  refine ⟨N,fun L _ _ φ cap ↦ ?_⟩
  let P (v : Vec L p) : GeometricPoint (Spec (.of R₀)) := ⟨L,Spec.map (CommRingCat.ofHom ((MvPolynomial.eval v).comp φ))⟩
  let Q (v : Vec L p) := PrimeSpectrum.comap φ (parameterPoint (MvPolynomial.aeval v))
  let S (a : Fin s.n) : Set (Vec L p) := {z | Q z ∈ Set.range (B.inclusion.map (s.inclusion a)).base}
  obtain ⟨cx,cov⟩ := parts L φ cap
  refine ⟨List.ofFn S,by simpa using ls,fun z ↦ ?_,?_⟩
  · obtain ⟨a,h,_⟩ := cov z
    exact ⟨S a,List.mem_ofFn.mpr ⟨a,rfl⟩,h⟩
  · intro W hW
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hW
    refine ⟨cx a,fun z hz t ht ψ n i ↦ ?_⟩
    let v := B.inclusion.map (s.inclusion a)
    have := s.isImmersion a
    let : IrreducibleSpace (s.piece a).obj := irr a
    have : ConnectedSpace (B.inclusion.obj (s.piece a)) := IrreducibleSpace.connectedSpace (s.piece a).obj
    have same (x : Vec L p) : (P x).hom default=Q x := by
      let d : Spec (.of L) := default
      change PrimeSpectrum.comap ((MvPolynomial.eval x).comp φ) d = _
      apply PrimeSpectrum.ext
      ext b
      change MvPolynomial.eval x (φ b) ∈ d.asIdeal ↔ MvPolynomial.aeval x (φ b)=0
      rw [d.asIdeal.eq_bot_of_prime,Ideal.mem_bot,MvPolynomial.aeval_eq_eval]
    have points (x : Vec L p) (h : x ∈ S a) : ∃ e : GeometricPoint (s.piece a).obj,e.map v=P x := by
      obtain ⟨h',fac⟩ := Katz.factorImmersionOfReduced v (P x).hom (by
        rintro _ ⟨y,rfl⟩
        exact (congrArg (P x).hom (Subsingleton.elim y default) |>.trans (same x)) ▸ h)
      exact ⟨⟨L,h'⟩,by change (⟨L,h' ≫ v⟩ : GeometricPoint (Spec (.of R₀)))=⟨L,(P x).hom⟩;rw [fac]⟩
    obtain ⟨x,ex⟩ := points z hz
    obtain ⟨y,ey⟩ := points t ht
    change Nonempty (geometricCompactFibre π J (G ψ n) (P z) i ≅ geometricCompactFibre π J (G ψ n) (P t) i)
    rw [←ex,←ey]
    exact ⟨geometricCompactFibre_stratumIso π J (G ψ n) v i (lc ψ a n i) x y⟩

end DimensionGrowth.Fourier
