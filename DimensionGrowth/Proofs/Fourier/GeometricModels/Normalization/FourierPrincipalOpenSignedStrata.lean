/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedFamilySignedStrata
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierPrincipalOpenLissityWitness
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedParameterStrata
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzConstructibleLineStrata

/-! The true signed compact image for a moving principal open in a closed
equation family has a simultaneous bounded coordinate stratification. -/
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

variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] {n : ℕ}
    (J : Ideal (Poly R n)) (D : Poly R n)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "Ω" => Alg k
local notation "Q" => principalEquationRing J D

abbrev principalEquationProjection {R : Type} [CommRing R] {n : ℕ} (J : Ideal (Poly R n)) (D : Poly R n) :=
  Spec.algebraMap (Poly R n ⧸ J) (principalEquationRing J D) ≫ sp (Ideal.Quotient.mk J) ≫ Spec.algebraMap R (Poly R n)

theorem principalEquationProjection_eq {R : Type} [CommRing R] {n : ℕ} (J : Ideal (Poly R n)) (D : Poly R n) :
    principalEquationProjection J D = Spec.algebraMap R (principalEquationRing J D) := by
  unfold principalEquationProjection Spec.algebraMap
  rw [←Spec.map_comp,←Spec.map_comp]
  rfl

def principalFibreLabels {p : ℕ} (r w : principalEquationRing J D) (A : Phase k p n)
    (z : Vec (Alg k) p) (b : R →ₐ[k] Alg k) : Prop :=
  A.domain z = principalEquationPoints J D b.toRingHom ∧ ∀ x : principalEquationPoints J D b.toRingHom,
    principalEquationEvaluation J D b.toRingHom x r = A.value z x.val ∧ principalEquationEvaluation J D b.toRingHom x w = A.unit z x.val

variable [Nontrivial (principalEquationRing J D)] (r w : principalEquationRing J D) (unit : IsUnit w)
    (ι : Coeff →+* ℂ) (odd : ringChar k ≠ 2) [IsNoetherianRing R] (B : BigEtaleSite.{0})
    (mem : B.Contains (Spec (.of R))) (src : B.Contains (Spec (.of (principalEquationRing J D))))
local notation "π" => principalEquationProjection J D
variable [IsSeparated (principalEquationProjection J D)] [LocallyOfFinitePresentation (principalEquationProjection J D)]
    [QuasiCompact (principalEquationProjection J D)] (j : CompactificationOf (Over.mk (principalEquationProjection J D)))
local notation "atPoint" φ:arg z:arg => ((MvPolynomial.aeval (R:=Ω) z).restrictScalars k).comp φ
include unit odd mem src j

/-- One bound controls the whole parameter stratification of the localized
family and the degree of a dense principal cut on each component. The
certificate is for the open source itself, with its signed compact image. -/
theorem principalOpen_boundedSignedStrata {K : Type} [Field K] [PerfectField K] (base : Spec (.of R) ⟶ Spec (.of K))
    [LocallyOfFiniteType base] (p : ℕ) (budget : R → ℕ) :
    ∃ N : ℕ,∀ (φ : R →ₐ[k] Poly (Alg k) p), (∀ b,(φ b).totalDegree ≤ budget b) →
      ∃ (m : ℕ) (U : Fin m → Set (Vec (Alg k) p)),m ≤ N ∧ (∀ z, ∃! a,z ∈ U a) ∧ (∀ a,complexity (U a) N) ∧
        (∀ (e : ℕ) (S C : Set (Vec (Alg k) p)),topComponent S C e →
          ∃ (a : Fin m) (h : Poly (Alg k) p),h ∉ vanishingIdeal (Alg k) C ∧ h.totalDegree ≤ N ∧
            (∀ z ∈ C,eval z h ≠ 0 → z ∈ U a) ∧ dimAtMost (C \ U a) ((e:ℤ)-1)) ∧
        ∀ a (A : Phase k p n), (∀ z ∈ U a,principalFibreLabels J D r w A z (atPoint φ z)) →
          ∀ (ψ : AddChar k ℂ) (i : ℕ),PrincipalOpenSignedLissity ι ψ A i (U a) := by
  classical
  have two : IsUnit (2 : Q) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k _)
  let et := (cover_finiteEtale w unit two).1
  obtain ⟨N,s,num,_,parts,loc⟩ := signedOrder_boundedParameterStrata ι w et r B mem (π) j src unit odd base p budget
  obtain ⟨M,cut⟩ := stratification_boundedComponent B mem s budget
  refine ⟨N+M,fun φ cap ↦ ?_⟩
  let v (a : Fin s.n) := B.inclusion.map (s.inclusion a)
  let U (a : Fin s.n) : Set (Vec (Alg k) p) :=
    {z | PrimeSpectrum.comap φ.toRingHom (parameterPoint (aeval z)) ∈ Set.range (v a).base}
  obtain ⟨cx,cov⟩ := parts (Alg k) φ.toRingHom cap
  refine ⟨s.n,U,by omega,cov,fun a ↦ (cx a).enlarge (by omega),?_,?_⟩
  · intro e S C top
    let P : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,top.2.1⟩
    let : (vanishingIdeal (Alg k) C).IsPrime := top.2.1
    obtain ⟨a,h,nz,deg,hit⟩ := cut (Alg k) p φ.toRingHom cap P
    have on (z) (hz : z ∈ C) (nd : eval z h ≠ 0) : z ∈ U a :=
      hit (parameterPoint (aeval z)) (fun f hf ↦ hf z hz) (by change ¬aeval z h=0; simpa only [aeval_eq_eval] using nd)
    exact ⟨a,h,nz,by omega,on,principalCut_dimension C top.2.2.1 nz Set.sdiff_subset
      (fun z hz ↦ by_contra fun nd ↦ hz.2 (on z hz.1 nd))⟩
  · intro a A model ψ i
    have := s.isImmersion a
    let fst := pullback.fst (v a) (sp φ.toRingHom)
    let snd := pullback.snd (v a) (sp φ.toRingHom)
    obtain ⟨point,coords,image⟩ := coordinateStratum_pullbackPoints (v a) φ.toRingHom
    refine .ofInverseGraph odd _ snd (inferInstanceAs (IsImmersion (pullback.snd (v a) (sp φ.toRingHom))))
      point coords image R J D r w unit et j (fst ≫ v a) ?_ ?_
    · intro z
      refine ⟨atPoint φ z.val,?_,model z.val z.property⟩
      rw [show fst ≫ v a = snd ≫ sp φ.toRingHom from pullback.condition,←Category.assoc,coords z,←Spec.map_comp]
      rfl
    · intro t
      exact isFiniteTypeLocallyConstant_congr _ (characterOrderLevel ι ψ (t+1))
        (etaleModuleInverseImageCompObjIso _ fst (v a) _).symm
        (Katz.finiteTypeLisse_inverseImage fst _ _ (loc ψ a t i))

/-- A constant coefficient point gives lissity on the entire original
parameter space, in all degrees and for every character. -/
theorem principalOpen_constantSignedLissity {K : Type} [Field K] [PerfectField K] (base : Spec (.of R) ⟶ Spec (.of K))
    [LocallyOfFiniteType base] {p : ℕ} (b : R →ₐ[k] Alg k) (A : Phase k p n)
    (labels : ∀ z,principalFibreLabels J D r w A z b) (ψ : AddChar k ℂ) (i : ℕ) :
    PrincipalOpenSignedLissity ι ψ A i Set.univ := by
  classical
  have two : IsUnit (2 : Q) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k _)
  let et := (cover_finiteEtale w unit two).1
  obtain ⟨s,_,_,_,loc⟩ := signedOrder_allCharactersStratification ι w et r B (B.obj _ mem) (π) j src unit odd base
  let f := sp b.toRingHom
  obtain ⟨a,on⟩ : ∃ a,f default ∈ Set.range (B.inclusion.map (s.inclusion a)).base :=
    Set.mem_iUnion.mp (s.covers ▸ Set.mem_univ _)
  let v := B.inclusion.map (s.inclusion a)
  have := s.isImmersion a
  obtain ⟨l,fac⟩ := Katz.factorImmersionOfReduced v f (by
    rintro _ ⟨x,rfl⟩
    exact (congrArg f (Subsingleton.elim x default)) ▸ on)
  let c := Spec.algebraMap (Alg k) (Poly (Alg k) p)
  refine .ofInverseGraph odd _ (𝟙 _) inferInstance (fun z ↦ sp (eval z.val))
    (fun _ ↦ Category.comp_id _) (fun _ _ _ ↦ Set.mem_univ _) R J D r w unit et j (c ≫ f) ?_ ?_
  · intro z
    refine ⟨b,?_,labels z.val⟩
    rw [← Category.assoc]
    have eq : sp (eval z.val) ≫ c = 𝟙 _ := by
      unfold c Spec.algebraMap
      rw [←Spec.map_comp,←Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun a ↦ eval_C ..)))
    rw [eq,Category.id_comp]
  · intro t
    rw [←fac,←Category.assoc]
    exact isFiniteTypeLocallyConstant_congr _ (characterOrderLevel ι ψ (t+1))
      (etaleModuleInverseImageCompObjIso _ (c ≫ l) v _).symm
      (Katz.finiteTypeLisse_inverseImage (c ≫ l) _ _ (loc ψ a t i))

end DimensionGrowth.Fourier
