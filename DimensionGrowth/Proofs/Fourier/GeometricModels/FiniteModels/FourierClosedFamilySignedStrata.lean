/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericPrincipalRanks
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceSignedStrata
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedParameterStrata
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzConstructibleLineStrata
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks

/-! Pullback of the simultaneous signed stratification of a closed equation
family to the original affine parameter coordinates. Each coordinate part
carries the actual compact cohomology at every precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign CurveMarkedIdeal
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

section Immersion
variable {R L : Type} [CommRing R] [Field L] {p : ℕ} {T : Scheme.{0}}
    (v : T ⟶ Spec (.of R)) [IsImmersion v] (φ : R →+* Poly L p)
local notation "U" => {z : Vec L p | PrimeSpectrum.comap φ (parameterPoint (aeval z)) ∈ Set.range v.base}

private theorem parameterValue (z : Vec L p) (x : Spec (.of L)) :
    (sp (eval z) ≫ sp φ) x = PrimeSpectrum.comap φ (parameterPoint (aeval z)) := by
  apply PrimeSpectrum.ext
  ext r
  change eval z (φ r) ∈ x.asIdeal ↔ aeval z (φ r) = 0
  rw [x.asIdeal.eq_bot_of_prime,Ideal.mem_bot,aeval_eq_eval]

/-- The pullback immersion represents precisely the coordinate stratum on
field-valued parameters. Its points and the maps to both bases are explicit. -/
theorem coordinateStratum_pullbackPoints :
    ∃ point : U → (Spec (.of L) ⟶ pullback v (sp φ)),
      (∀ z : U, point z ≫ pullback.snd v (sp φ) = sp (eval z.val)) ∧
      ∀ z : Vec L p, ∀ h : Spec (.of L) ⟶ pullback v (sp φ),
        h ≫ pullback.snd v (sp φ) = sp (eval z) → z ∈ U := by
  classical
  have lifts (z : U) := Katz.factorImmersionOfReduced v (sp (eval z.val) ≫ sp φ) (by
    rintro _ ⟨x,rfl⟩
    rw [parameterValue φ]
    exact z.property)
  choose lift fac using lifts
  refine ⟨fun z ↦ pullback.lift (lift z) (sp (eval z.val)) (fac z),fun z ↦ pullback.lift_snd ..,?_⟩
  intro z h hz
  let x : Spec (.of L) := default
  refine ⟨(h ≫ pullback.fst v (sp φ)) x,?_⟩
  change ((h ≫ pullback.fst v (sp φ)) ≫ v) x = _
  rw [Category.assoc,pullback.condition,← Category.assoc,hz,parameterValue φ]
end Immersion

section Equations
variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] {n : ℕ}
    (I : Ideal (Poly R n)) [Nontrivial (Poly R n ⧸ I)] (F H : Poly R n)
local notation "Ω" => Alg k
local notation "π" => sp (Ideal.Quotient.mk I) ≫ Spec.algebraMap R (Poly R n)
local notation "atPoint" φ:arg z:arg => ((MvPolynomial.aeval (R:=Ω) z).restrictScalars k).comp φ

/-- Simultaneous identification of the original phase, domain and quadratic
unit with the specializations of a closed equation family. -/
def PresentsClosedSignedFamily {p : ℕ} (φ : R →ₐ[k] Poly (Alg k) p) (A : Phase k p n)
    (U : Set (Vec (Alg k) p)) : Prop :=
  ∀ z ∈ U, let b := (atPoint φ z).toRingHom
    A.domain z = zeroLocus (Alg k) (I.map (MvPolynomial.map (σ:=Fin n) b)) ∧
      represents (MvPolynomial.map b F) (A.domain z) (A.value z) ∧
        represents (MvPolynomial.map b H) (A.domain z) (A.unit z)

variable (ι : Coeff →+* ℂ)
local notation "r₀" => Ideal.Quotient.mk I F
local notation "w₀" => Ideal.Quotient.mk I H

/-- For one closed family the number of pieces, their complexity, and the
degree of a principal cut through each generic point are bounded before the
polynomial substitution. All characters and degrees use the same pieces.
The phase need only have the specified equations on the piece in question. -/
theorem closedFamily_boundedSignedStrata [IsNoetherianRing R] (unit : IsUnit (w₀)) (odd : ringChar k ≠ 2)
    (B : BigEtaleSite.{0}) (mem : B.Contains (Spec (.of R))) (src : B.Contains (Spec (.of (Poly R n ⧸ I))))
    [IsSeparated (π)] [LocallyOfFinitePresentation (π)] [QuasiCompact (π)] (j : CompactificationOf (Over.mk (π)))
    {K : Type} [Field K] [PerfectField K] (base : Spec (.of R) ⟶ Spec (.of K)) [LocallyOfFiniteType base]
    (p : ℕ) (w : R → ℕ) : ∃ N : ℕ, ∀ (φ : R →ₐ[k] Poly (Alg k) p), (∀ b,(φ b).totalDegree ≤ w b) →
      ∃ (m : ℕ) (U : Fin m → Set (Vec (Alg k) p)), m ≤ N ∧ (∀ z, ∃! a,z ∈ U a) ∧
        (∀ a,complexity (U a) N) ∧
        (∀ (e : ℕ) (S C : Set (Vec (Alg k) p)), topComponent S C e →
          ∃ (a : Fin m) (D : Poly (Alg k) p), D ∉ vanishingIdeal (Alg k) C ∧ D.totalDegree ≤ N ∧
            (∀ z ∈ C, eval z D ≠ 0 → z ∈ U a) ∧ dimAtMost (C \ U a) ((e:ℤ)-1)) ∧
        ∀ a (A : Phase k p n), PresentsClosedSignedFamily I F H φ A (U a) →
          ∀ (ψ : AddChar k ℂ) (i : ℕ), SignedCompactLissity ι ψ A i (U a) ∧
            ∀ (E : EtaleData), ∀ z ∈ U a, ∀ t ∈ U a,
              (E.withGeometricRanks ι).rank A ψ z i = (E.withGeometricRanks ι).rank A ψ t i := by
  classical
  have two : IsUnit (2 : Poly R n ⧸ I) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k _)
  let et := (cover_finiteEtale (w₀) unit two).1
  let Y := B.obj (Spec (.of R)) mem
  obtain ⟨N,s,len,irr,parts,loc⟩ := signedOrder_boundedParameterStrata ι (w₀) et (r₀) B mem (π) j src unit odd base p w
  obtain ⟨M,cut⟩ := stratification_boundedComponent B mem s w
  refine ⟨N+M,fun φ cap ↦ ?_⟩
  let v (a : Fin s.n) := B.inclusion.map (s.inclusion a)
  let U (a : Fin s.n) : Set (Vec (Alg k) p) :=
    {z | PrimeSpectrum.comap φ.toRingHom (parameterPoint (aeval z)) ∈ Set.range (v a).base}
  obtain ⟨cx,cov⟩ := parts (Alg k) φ.toRingHom cap
  refine ⟨s.n,U,by omega,cov,fun a ↦ (cx a).enlarge (by omega),?_,?_⟩
  · intro e S C top
    let Q : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,top.2.1⟩
    let : (vanishingIdeal (Alg k) C).IsPrime := top.2.1
    obtain ⟨a,D,nz,deg,hit⟩ := cut (Alg k) p φ.toRingHom cap Q
    have on (z) (hz : z ∈ C) (nd : eval z D ≠ 0) : z ∈ U a :=
      hit (parameterPoint (aeval z)) (fun q hq ↦ hq z hz)
        (by change ¬aeval z D=0; simpa only [aeval_eq_eval] using nd)
    exact ⟨a,D,nz,by omega,on,principalCut_dimension C top.2.2.1 nz Set.sdiff_subset
      (fun z hz ↦ by_contra (fun nd ↦ hz.2 (on z hz.1 nd)))⟩
  · intro a A model ψ i
    have inst := s.isImmersion a
    let Z := pullback (v a) (sp φ.toRingHom)
    let fst := pullback.fst (v a) (sp φ.toRingHom)
    let snd := pullback.snd (v a) (sp φ.toRingHom)
    let g := fst ≫ v a
    obtain ⟨point,coordinates,image⟩ := coordinateStratum_pullbackPoints (v a) φ.toRingHom
    have specializationMap (z : U a) : (point z ≫ fst) ≫ v a = sp (atPoint φ z.val).toRingHom := by
      rw [Category.assoc,show fst ≫ v a = snd ≫ sp φ.toRingHom from pullback.condition,
        ← Category.assoc,coordinates z,← Spec.map_comp]
      rfl
    constructor
    · refine .ofEquations odd Z snd (inferInstanceAs (IsImmersion (pullback.snd (v a) (sp φ.toRingHom))))
        point coordinates image R I F H unit et j g ?_ ?_
      · intro z
        obtain ⟨dom,val,wt⟩ := model z.val z.property
        exact ⟨atPoint φ z.val,(Category.assoc ..).symm.trans (specializationMap z),dom,fun x hx ↦ ⟨val x hx,wt x hx⟩⟩
      · intro t
        exact isFiniteTypeLocallyConstant_congr _ (characterOrderLevel ι ψ (t+1))
          (etaleModuleInverseImageCompObjIso _ fst (v a) _).symm
          (Katz.finiteTypeLisse_inverseImage fst _ _ (loc ψ a t i))
    · let : IrreducibleSpace (s.piece a).obj := irr a
      let : ConnectedSpace (s.piece a).obj := IrreducibleSpace.connectedSpace (s.piece a).obj
      intro E z hz t ht
      let pt (x : U a) : GeometricPoint (s.piece a).obj := ⟨Alg k,point x ≫ fst⟩
      have compare (x : U a) : (E.withGeometricRanks ι).rank A ψ x.val i =
          geometricSignedFibreRank ι (w₀) et (r₀) B Y (π) j ψ ((pt x).map (v a)) i := by
        obtain ⟨dom,val,wt⟩ := model x.val x.property
        have eq : (pt x).map (v a) = ⟨Alg k,sp (atPoint φ x.val).toRingHom⟩ :=
          congrArg (fun f ↦ (⟨Alg k,f⟩ : GeometricPoint (Spec (.of R)))) (specializationMap x)
        rw [eq]
        exact closedFamily_geometricRank I F H ι et E A x.val (atPoint φ x.val) dom val wt unit odd B mem j ψ i
      exact (compare ⟨z,hz⟩).trans ((signedStratum_fibreOrderRank_eq ι ψ (w₀) et (r₀) B Y (π) j
        (s.piece a) (v a) i (fun t ↦ loc ψ a t i) (pt ⟨z,hz⟩) (pt ⟨t,ht⟩)).trans (compare ⟨t,ht⟩).symm)
end Equations

end DimensionGrowth.Fourier
