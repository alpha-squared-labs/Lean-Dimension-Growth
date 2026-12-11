/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierAllUnitSectionRanks
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedUnitLocus
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockVector

/-! Scheme-theoretic base change for closed affine graph presentations.
The reduced-support comparison and the Kummer localization use their original maps. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Fourier
open ConstructiblePhaseModel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

section Quotient
variable {A D : Type} [CommRing A] [CommRing D] (φ : A →+* D) (I : Ideal A) (J : Ideal D)
    (eqn : J = I.map φ)

def closedSectionRingMap : A ⧸ I →+* D ⧸ J :=
  Ideal.quotientMap J φ (Ideal.map_le_iff_le_comap.mp (le_of_eq eqn.symm))

/-- The literal pullback square for a family of equations after a ring
substitution, with the specified specialized quotient in the upper corner. -/
theorem closedSectionRingMap_cartesian :
    IsPullback (sp (closedSectionRingMap φ I J eqn)) (sp (Ideal.Quotient.mk J))
      (sp (Ideal.Quotient.mk I)) (sp φ) := by
  apply isPullback_SpecMap_of_isPushout
  refine IsPushout.mk' ?_ ?_ ?_
  · exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  · intro V p q _ h
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (fun f : CommRingCat.of D ⟶ V ↦ f.hom x) h
  · intro V p q h
    have van : J ≤ RingHom.ker q.hom := by
      rw [eqn,Ideal.map_le_iff_le_comap]
      intro x hx
      change q.hom (φ x) = 0
      have e := congrArg (fun f : CommRingCat.of A ⟶ V ↦ f.hom x) h
      change p.hom (Ideal.Quotient.mk I x) = q.hom (φ x) at e
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero] at e
      exact e.symm
    let m := CommRingCat.ofHom (Ideal.Quotient.lift J q.hom (fun _ hx ↦ van hx))
    refine ⟨m,?_,rfl⟩
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (congrArg (fun f : CommRingCat.of A ⟶ V ↦ f.hom x) h).symm
end Quotient

section Closed
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] {n : ℕ}
    {S : Set (Vec (Alg k) n)} {f h : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k:=k) S f)
    (U : ConstructiblePhaseModel (k:=k) S h) (closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) S)=S)
    (nz : ∀ x ∈ S, h x ≠ 0)
local notation "Ω" => Alg k
local notation "D" => fourierComponentRing S
local notation "loc" => algebraMap (D) U.unitChart
local notation "inc" => M.interiorOpen.ι

include closed in
omit [Fintype k] in
/-- A closed support occupies the whole reduced affine chart, including
its generic scheme points. -/
theorem closedGraphInterior_isIso : IsIso (inc) := by
  apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
  refine ⟨inferInstance,⟨Set.range_eq_univ.mp ?_⟩⟩
  rw [Scheme.Opens.range_ι]
  change interior M.locus = Set.univ
  rw [M.locus_eq_univ_of_closed closed,interior_univ]

include closed in
/-- Convert a cartesian square for the reduced coordinate algebra into the
original signed graph chart. No Kummer localization or second square remains
to construct. -/
def signedGraphSection_of_closedCoordinates {Y W : Scheme.{0}} (π : Spec (.of A) ⟶ Y) (g : W ⟶ Y)
    (w : W ⟶ Spec (.of Ω)) (q : Spec (.of (D)) ⟶ W) [IsSeparated q] [LocallyOfFiniteType q]
    (overField : q ≫ w = Spec.algebraMap Ω (D)) (a : A →+* (D)) (sq : IsPullback (sp a) q π g)
    (base : ∀ c,a (algebraMap k A c) = algebraMap Ω (D) (algebraMap k Ω c))
    (r u : A) (hr : a r=M.phase) (hu : a u=U.phase) : SignedGraphSection r u π g w M U nz := by
  let e := interiorToUnitInteriorIso M U nz
  let fac := interiorToUnitInteriorIso_fac M U nz
  have : IsIso (inc) := closedGraphInterior_isIso M closed
  have top : ((e.hom ≫ U.unitChartInterior.ι) ≫ sp ((loc).comp a)) = (inc) ≫ sp a := by
    rw [show sp ((loc).comp a) = Spec.algebraMap (D) U.unitChart ≫ sp a from Spec.map_comp (CommRingCat.ofHom a) (CommRingCat.ofHom (loc))]
    simpa only [Category.assoc] using congrArg (· ≫ sp a) fac
  have ext : Spec.algebraMap (D) U.unitChart ≫ Spec.algebraMap Ω (D) = Spec.algebraMap Ω U.unitChart := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq Ω (D) U.unitChart).symm)
  have : CompactSpace M.interiorOpen.toScheme :=
    (Scheme.homeoOfIso (asIso (inc))).symm.compactSpace
  have : QuasiSeparatedSpace M.interiorOpen.toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (inc)
  refine { openLocus := M.locus_eq_univ_of_closed closed ▸ isOpen_univ
           coefficients := (loc).comp a
           constants := fun c ↦ (congrArg (loc) (base c)).trans (IsScalarTower.algebraMap_apply Ω (D) U.unitChart _).symm
           phase := congrArg (loc) hr
           unit := congrArg (loc) hu
           projection := (inc) ≫ q
           cartesian := ?_
           geometric := ?_ }
  · rw [top]
    apply sq.of_iso' (asIso (inc)) (.refl _) (.refl _) (.refl _) <;> simp
  · rw [Category.assoc,overField,←ext,←Category.assoc U.unitChartInterior.ι,←Category.assoc e.hom]
    exact congrArg (· ≫ Spec.algebraMap Ω (D)) fac
end Closed
end DimensionGrowth.Fourier
